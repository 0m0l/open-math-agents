import OMAReductions.R_oeis_a394083_R1_H3_R1_H1_R1
import Mathlib

-- Step oeis-a394083.R1.H3.R1.H1.R1.H1: hypothesis H1 of reduction oeis-a394083.R1.H3.R1.H1.R1
-- Credit: @doncan-orozco

/-! The orders n % 24 = 7 of the complement of the n-cycle. A triangular rotation system of
K_n minus three paths comes from a cyclic pattern of index two on a ring, one added handle and a
few edge flips; deleting one edge from it leaves the cycle complement with the required faces.
Small orders are given as tables. -/

section
namespace CycSevenBridge
open Equiv OMA.S_oeis_a394083

theorem next_eq {n i : ℕ} (hi : i < n) :
    (i + 1) % n = if i + 1 < n then i + 1 else 0 := by
  split
  · exact Nat.mod_eq_of_lt (by assumption)
  · have h : i + 1 = n := by omega
    rw [h, Nat.mod_self]

theorem dart_equiv {n : ℕ} (hn : 8 ≤ n) :
    ∃ equiv : (Fin n × Fin (n - 3)) ≃ Dart n, ∀ p, (equiv p).val.1 = p.1 := by
  let dartAt (i : Fin n) (k : Fin (n - 3)) : Dart n := by
    let j := if i.val + k.val + 2 < n then i.val + k.val + 2 else i.val + k.val + 2 - n
    have hk := k.isLt
    have hi := i.isLt
    have hj : j < n := by dsimp [j]; split <;> omega
    refine ⟨(i, ⟨j, hj⟩), ?_, ?_, ?_⟩
    · intro h
      have h' := congrArg Fin.val h
      change i.val = j at h'
      dsimp [j] at h'
      split at h' <;> omega
    · change (i.val + 1) % n ≠ j
      rw [next_eq hi]
      dsimp [j]
      split <;> split <;> omega
    · change (j + 1) % n ≠ i.val
      rw [next_eq hj]
      dsimp [j]
      split <;> split <;> omega

  let dartIndex (d : Dart n) : Fin n × Fin (n - 3) := by
    rcases d with ⟨⟨i, j⟩, hne, hij, hji⟩
    simp only at hne hij hji
    have hi := i.isLt
    have hj := j.isLt
    have hne' : i.val ≠ j.val := fun h => hne (Fin.ext h)
    rw [next_eq hi] at hij
    rw [next_eq hj] at hji
    let gap := if i.val ≤ j.val then j.val - i.val else n + j.val - i.val
    have hgap : 2 ≤ gap ∧ gap ≤ n - 2 := by
      dsimp [gap]
      split at hij <;> split at hji <;> split <;> omega
    exact (i, ⟨gap - 2, by omega⟩)

  have dartAt_index (d : Dart n) :
      dartAt (dartIndex d).1 (dartIndex d).2 = d := by
    rcases d with ⟨⟨i, j⟩, hne, hij, hji⟩
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · apply Fin.ext
      have hi := i.isLt
      have hj := j.isLt
      simp only at hne hij hji
      have hne' : i.val ≠ j.val := fun h => hne (Fin.ext h)
      rw [next_eq hi] at hij
      rw [next_eq hj] at hji
      simp only [dartAt, dartIndex]
      split at hij <;> split at hji <;> split <;> split <;> omega

  have dartAt_injective (i : Fin n) :
      Function.Injective (dartAt i) := by
    intro k l h
    have hk := k.isLt
    have hl := l.isLt
    have hi := i.isLt
    have hs := congrArg (fun d : Dart n => d.val.2.val) h
    apply Fin.ext
    simp only [dartAt] at hs
    split at hs <;> split at hs <;> omega

  let equiv : (Fin n × Fin (n - 3)) ≃ Dart n :=
    Equiv.ofBijective (fun p => dartAt p.1 p.2) ⟨by
      rintro ⟨i, k⟩ ⟨j, l⟩ h
      have htail : i = j := congrArg (fun d : Dart n => d.val.1) h
      subst j
      exact Prod.ext rfl (dartAt_injective i h),
      fun d => ⟨dartIndex d, dartAt_index d⟩⟩
  exact ⟨equiv, fun _ => rfl⟩

theorem dart_card {n : ℕ} (hn : 8 ≤ n) : Nat.card (Dart n) = n * (n - 3) := by
  obtain ⟨equiv, _⟩ := dart_equiv hn
  rw [← Nat.card_congr equiv, Nat.card_prod, Nat.card_fin, Nat.card_fin]

theorem pow_mul_fix {X : Type} (φ : Perm X) {x : X} {n : ℕ} (h : (φ ^ n) x = x) :
    ∀ j : ℕ, (φ ^ (n * j)) x = x
  | 0 => by simp
  | j + 1 => by rw [Nat.mul_succ, pow_add, Perm.mul_apply, h, pow_mul_fix φ h j]

theorem pow_mod_fix {X : Type} (φ : Perm X) {x : X} {n : ℕ} (h : (φ ^ n) x = x) (k : ℕ) :
    (φ ^ k) x = (φ ^ (k % n)) x := by
  conv_lhs => rw [← Nat.div_add_mod k n]
  rw [add_comm, pow_add, Perm.mul_apply, pow_mul_fix φ h]

/-- A permutation without fixed points or 2-cycles, all of whose orbits are triangles except one
orbit of length four, has `(card - 1) / 3` orbits. -/
theorem count_quad {X : Type} [Finite X] (φ : Perm X) (q : X)
    (h1 : ∀ x, φ x ≠ x) (h2 : ∀ x, φ (φ x) ≠ x) (h4 : (φ ^ 4) q = q)
    (h3 : ∀ x, ¬ φ.SameCycle q x → (φ ^ 3) x = x) :
    3 * Nat.card (Quotient (Perm.SameCycle.setoid φ)) + 1 = Nat.card X := by
  classical
  have hfin := Fintype.ofFinite X
  let S := Perm.SameCycle.setoid φ
  have hpow : ∀ (k : ℕ) (x : X), (Quotient.mk S ((φ ^ k) x)) = Quotient.mk S x := fun k x =>
    Quotient.sound ((Perm.sameCycle_pow_left).2 (Perm.SameCycle.refl _ _))
  have hq4 : ∀ x, φ.SameCycle q x → (φ ^ 4) x = x := by
    intro x hx
    obtain ⟨i, rfl⟩ := hx.exists_nat_pow_eq
    rw [← Perm.mul_apply, ← pow_add, add_comm, pow_add, Perm.mul_apply, h4]
  have hout : ∀ c : Quotient S, Quotient.mk S c.out = c := Quotient.out_eq
  let c0 : Quotient S := Quotient.mk S q
  let o := c0.out
  have ho : φ.SameCycle q o := (Quotient.exact (hout c0)).symm
  have ho4 := hq4 o ho
  -- the three powers below 3 differ from the third power on the quad orbit
  have hsimp : ∀ x : X, (φ ^ 4) x = x →
      (φ ^ 3) x ≠ x ∧ (φ ^ 3) x ≠ φ x ∧ (φ ^ 3) x ≠ φ (φ x) := by
    intro x hx
    have e4 : φ ((φ ^ 3) x) = x := by rw [← Perm.mul_apply, ← pow_succ']; exact hx
    have e3 : (φ ^ 3) x = φ (φ (φ x)) := by simp [pow_succ, Perm.mul_apply]
    refine ⟨fun e => h1 x (by rw [e] at e4; exact e4), fun e => ?_, fun e => ?_⟩
    · rw [e3] at e
      exact h2 x (φ.injective e)
    · rw [e3] at e
      exact h1 x (φ.injective (φ.injective e))
  let m := (φ ^ 3) o
  let g : Quotient S × Fin 3 → X := fun c => (φ ^ c.2.val) c.1.out
  have ginj : Function.Injective g := by
    rintro ⟨c, i⟩ ⟨d, j⟩ e
    change (φ ^ i.val) c.out = (φ ^ j.val) d.out at e
    have hcd : c = d := by
      have := congrArg (Quotient.mk S) e
      rwa [hpow, hpow, hout, hout] at this
    subst hcd
    have hij : i = j := by
      generalize c.out = x at e
      fin_cases i <;> fin_cases j <;> first
        | rfl
        | (exfalso
           simp only [pow_succ, pow_zero, one_mul, Perm.mul_apply, Perm.one_apply] at e
           first
             | exact h1 x e
             | exact h1 x e.symm
             | exact h2 x e
             | exact h2 x e.symm
             | exact h1 x (φ.injective e)
             | exact h1 x (φ.injective e).symm)
    rw [hij]
  have gne : ∀ c, g c ≠ m := by
    rintro ⟨c, i⟩ e
    change (φ ^ i.val) c.out = (φ ^ 3) o at e
    have hc : c = c0 := by
      have := congrArg (Quotient.mk S) e
      rwa [hpow, hpow, hout, hout] at this
    subst hc
    obtain ⟨n1, n2, n3⟩ := hsimp o ho4
    fin_cases i
    · exact n1 (by simpa using e.symm)
    · exact n2 (by simpa using e.symm)
    · exact n3 (by simpa [pow_succ, Perm.mul_apply] using e.symm)
  have gsurj : ∀ p, p ≠ m → ∃ c, g c = p := by
    intro p hp
    let c := Quotient.mk S p
    have hsc : φ.SameCycle c.out p := Quotient.exact (hout c)
    obtain ⟨k, hk⟩ := hsc.exists_nat_pow_eq
    by_cases hqc : φ.SameCycle q c.out
    · have hcc : c = c0 := by
        rw [← hout c]; exact (Quotient.sound hqc).symm
      have h4c := hq4 _ hqc
      rw [pow_mod_fix φ h4c] at hk
      have hlt : k % 4 < 4 := Nat.mod_lt _ (by omega)
      by_cases h3' : k % 4 = 3
      · exfalso; apply hp
        rw [← hk, h3']
        show (φ ^ 3) c.out = (φ ^ 3) c0.out
        rw [hcc]
      · exact ⟨(c, ⟨k % 4, by omega⟩), hk⟩
    · have h3c := h3 _ hqc
      rw [pow_mod_fix φ h3c] at hk
      exact ⟨(c, ⟨k % 3, Nat.mod_lt _ (by omega)⟩), hk⟩
  let g' : Quotient S × Fin 3 → {x : X // x ≠ m} := fun c => ⟨g c, gne c⟩
  have hbij : Function.Bijective g' := by
    refine ⟨fun a b e => ginj (congrArg Subtype.val e), fun p => ?_⟩
    obtain ⟨c, hc⟩ := gsurj p.1 p.2
    exact ⟨c, Subtype.ext hc⟩
  have hc := Nat.card_eq_of_bijective g' hbij
  rw [Nat.card_prod, Nat.card_fin] at hc
  have hsub : Nat.card {x : X // x ≠ m} + 1 = Nat.card X := by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype,
      Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
    have : 0 < Fintype.card X := Fintype.card_pos_iff.mpr ⟨m⟩
    omega
  have hS : Nat.card (Quotient (Perm.SameCycle.setoid φ)) = Nat.card (Quotient S) := rfl
  omega

/-- Adjacency in the complement of the path `0, 1, …, n-1`. -/
def A (n : ℕ) (v u : Fin n) : Prop := v ≠ u ∧ v.val + 1 ≠ u.val ∧ u.val + 1 ≠ v.val

/-- The edge `{0, n-1}` that closes the path into the cycle. -/
def Del (n : ℕ) (v u : Fin n) : Prop := (v.val = 0 ∧ u.val = n - 1) ∨ (v.val = n - 1 ∧ u.val = 0)

theorem cadj_iff {n : ℕ} (hn : 3 ≤ n) (v u : Fin n) :
    (v ≠ u ∧ (v.val + 1) % n ≠ u.val ∧ (u.val + 1) % n ≠ v.val) ↔ (A n v u ∧ ¬ Del n v u) := by
  have hv := v.isLt
  have hu := u.isLt
  rw [next_eq hv, next_eq hu]
  simp only [A, Del, ne_eq, Fin.ext_iff]
  split_ifs <;> omega

open Classical in
/-- The rotation at `v` with the deleted neighbour skipped. -/
noncomputable def rho {n : ℕ} (τ : Fin n → Perm (Fin n)) (v u : Fin n) : Fin n :=
  if Del n v (τ v u) then τ v (τ v u) else τ v u

/-- A triangular rotation system of the path complement, with the edge joining the ends of the
path deleted, is a rotation system of the cycle complement with one face of length four and all
other faces triangles. -/
theorem cycle_of_tri {n : ℕ} (hn : 8 ≤ n) (τ : Fin n → Perm (Fin n))
    (cyc : ∀ v, (τ v).IsCycle)
    (supp : ∀ v u, τ v u ≠ u ↔ A n v u)
    (tri : ∀ u v, A n u v → τ (τ v u) v = u) :
    ∃ r : Perm (Dart n), IsRotation r ∧ 3 * faces r + 1 = n * (n - 3) := by
  classical
  have hn3 : 3 ≤ n := by omega
  have Asymm : ∀ {a b : Fin n}, A n a b → A n b a := fun h => ⟨Ne.symm h.1, h.2.2, h.2.1⟩
  have Anext : ∀ {v u : Fin n}, A n v u → A n v (τ v u) := by
    intro v u h
    have h1 : τ v u ≠ u := (supp v u).2 h
    exact (supp v _).1 (fun e => h1 ((τ v).injective e))
  have Dunique : ∀ {v x y : Fin n}, Del n v x → Del n v y → x = y := by
    intro v x y hx hy
    apply Fin.ext
    simp only [Del] at hx hy
    omega
  have rho_ok : ∀ v u, A n v u → ¬ Del n v u → A n v (rho τ v u) ∧ ¬ Del n v (rho τ v u) := by
    intro v u h _
    unfold rho
    by_cases hx : Del n v (τ v u)
    · rw [if_pos hx]
      have hA1 := Anext h
      refine ⟨Anext hA1, fun hy => ?_⟩
      exact (supp v _).2 hA1 (Dunique hx hy).symm
    · rw [if_neg hx]
      exact ⟨Anext h, hx⟩
  have rho_inj : ∀ v a b, ¬ Del n v a → ¬ Del n v b → rho τ v a = rho τ v b → a = b := by
    intro v a b ha hb e
    unfold rho at e
    by_cases hx : Del n v (τ v a) <;> by_cases hy : Del n v (τ v b) <;>
      simp only [hx, hy, ↓reduceIte] at e
    · exact (τ v).injective ((τ v).injective e)
    · exact (hb (by rw [← (τ v).injective e]; exact hx)).elim
    · exact (ha (by rw [(τ v).injective e]; exact hy)).elim
    · exact (τ v).injective e
  have hd : ∀ d : Dart n, A n d.val.1 d.val.2 ∧ ¬ Del n d.val.1 d.val.2 :=
    fun d => (cadj_iff hn3 _ _).1 d.property
  let r0 : Dart n → Dart n := fun d =>
    ⟨(d.val.1, rho τ d.val.1 d.val.2), (cadj_iff hn3 _ _).2 (rho_ok _ _ (hd d).1 (hd d).2)⟩
  have r0inj : Function.Injective r0 := by
    intro a b e
    have e' := Prod.ext_iff.mp (Subtype.ext_iff.mp e)
    have h1 : a.val.1 = b.val.1 := e'.1
    have h2 : rho τ a.val.1 a.val.2 = rho τ b.val.1 b.val.2 := e'.2
    rw [h1] at h2
    have h3 := rho_inj _ _ _ (by rw [← h1]; exact (hd a).2) (hd b).2 h2
    exact Subtype.ext (Prod.ext h1 h3)
  obtain ⟨r, hr⟩ : ∃ r : Perm (Dart n), ∀ d, (r d).val = (d.val.1, rho τ d.val.1 d.val.2) :=
    ⟨Equiv.ofBijective r0 (Finite.injective_iff_bijective.mp r0inj), fun d => rfl⟩
  -- the rotation
  have rot : IsRotation r := by
    refine ⟨fun d => by rw [hr], fun d e hde => ?_⟩
    obtain ⟨v, hv⟩ : ∃ v, d.val.1 = v := ⟨_, rfl⟩
    obtain ⟨a, ha⟩ : ∃ a, d.val.2 = a := ⟨_, rfl⟩
    have hAa : A n v a := by rw [← hv, ← ha]; exact (hd d).1
    have nb : ∀ i : ℕ, A n v ((τ v ^ i) a) := by
      intro i
      induction i with
      | zero => exact hAa
      | succ i ih => rw [pow_succ', Perm.mul_apply]; exact Anext ih
    have key : ∀ i : ℕ,
        (¬ Del n v ((τ v ^ i) a) → ∃ j : ℕ, ((r ^ j) d).val = (v, (τ v ^ i) a)) ∧
        (¬ Del n v ((τ v ^ (i + 1)) a) → ∃ j : ℕ, ((r ^ j) d).val = (v, (τ v ^ (i + 1)) a)) := by
      intro i
      induction i with
      | zero =>
        refine ⟨fun _ => ⟨0, by simp only [pow_zero, Perm.one_apply]; exact Prod.ext hv ha⟩,
          fun h => ⟨1, ?_⟩⟩
        simp only [zero_add, pow_one] at h ⊢
        rw [hr, hv, ha]
        unfold rho
        rw [if_neg h]
      | succ i ih =>
        refine ⟨ih.2, fun h => ?_⟩
        by_cases hy : Del n v ((τ v ^ (i + 1)) a)
        · have hx : ¬ Del n v ((τ v ^ i) a) := by
            intro hx
            have h3 := Dunique hx hy
            rw [pow_succ', Perm.mul_apply] at h3
            exact (supp v _).2 (nb i) h3.symm
          obtain ⟨j, hj⟩ := ih.1 hx
          refine ⟨j + 1, ?_⟩
          rw [pow_succ', Perm.mul_apply, hr, hj]
          have h4 : rho τ v ((τ v ^ i) a) = (τ v ^ (i + 1 + 1)) a := by
            unfold rho
            rw [← Perm.mul_apply (τ v) (τ v ^ i), ← pow_succ', if_pos hy, pow_succ' _ (i + 1),
              Perm.mul_apply]
          rw [h4]
        · obtain ⟨j, hj⟩ := ih.2 hy
          refine ⟨j + 1, ?_⟩
          rw [pow_succ', Perm.mul_apply, hr, hj]
          have h4 : rho τ v ((τ v ^ (i + 1)) a) = (τ v ^ (i + 1 + 1)) a := by
            unfold rho
            rw [← Perm.mul_apply (τ v) (τ v ^ (i + 1)), ← pow_succ', if_neg h]
          rw [h4]
    obtain ⟨b, hb⟩ : ∃ b, e.val.2 = b := ⟨_, rfl⟩
    have he1 : e.val.1 = v := hde ▸ hv
    have hAb : A n v b := by rw [← he1, ← hb]; exact (hd e).1
    have hDb : ¬ Del n v b := by rw [← he1, ← hb]; exact (hd e).2
    obtain ⟨i, hi⟩ := (cyc v).exists_pow_eq ((supp v a).2 hAa) ((supp v b).2 hAb)
    obtain ⟨j, hj⟩ := (key i).1 (by rw [hi]; exact hDb)
    refine ⟨(j : ℤ), ?_⟩
    rw [zpow_natCast]
    apply Subtype.ext
    rw [hj, hi]
    exact Prod.ext he1.symm hb.symm
  -- the faces
  refine ⟨r, rot, ?_⟩
  have hφ : ∀ x : Dart n, ((r * reversal n) x).val = (x.val.2, rho τ x.val.2 x.val.1) := by
    intro x
    rw [Perm.mul_apply, hr]
    rfl
  obtain ⟨F, hF⟩ : ∃ F : Fin n × Fin n → Fin n × Fin n, ∀ p, F p = (p.2, τ p.2 p.1) :=
    ⟨_, fun _ => rfl⟩
  have T2 : ∀ p : Fin n × Fin n, A n p.1 p.2 → F (F (F p)) = p := by
    rintro ⟨u, v⟩ h
    have t1 := tri u v h
    have t2 := tri v (τ v u) (Anext (Asymm h))
    rw [t1] at t2
    rw [hF, hF, hF]
    simp only [t1, t2]
  obtain ⟨z, hz⟩ : ∃ z : Fin n, z.val = 0 := ⟨⟨0, by omega⟩, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N : Fin n, N.val = n - 1 := ⟨⟨n - 1, by omega⟩, rfl⟩
  have hAzN : A n z N := by simp only [A, ne_eq, Fin.ext_iff, hz, hN]; omega
  have DzN : Del n z N := Or.inl ⟨hz, hN⟩
  have DNz : Del n N z := Or.inr ⟨hN, hz⟩
  obtain ⟨c, hc⟩ : ∃ c, τ N z = c := ⟨_, rfl⟩
  obtain ⟨d, hdd⟩ : ∃ d, τ z N = d := ⟨_, rfl⟩
  have hANc : A n N c := hc ▸ Anext (Asymm hAzN)
  have hAzd : A n z d := hdd ▸ Anext hAzN
  have ncz : ¬ Del n c z := by
    have := hANc.1; simp only [Del, ne_eq, Fin.ext_iff, hz, hN] at this ⊢; omega
  have nzd : ¬ Del n z d := by
    have h1 : τ z N ≠ N := (supp z N).2 hAzN
    rw [hdd] at h1
    simp only [Del, ne_eq, Fin.ext_iff, hz, hN] at h1 ⊢; omega
  have ndN : ¬ Del n d N := by
    have := hAzd.1; simp only [Del, ne_eq, Fin.ext_iff, hz, hN] at this ⊢; omega
  have nNc : ¬ Del n N c := by
    have h1 : τ N z ≠ z := (supp N z).2 (Asymm hAzN)
    rw [hc] at h1
    simp only [Del, ne_eq, Fin.ext_iff, hz, hN] at h1 ⊢; omega
  have f2 : F (N, c) = (c, z) := by
    rw [hF]; have := tri z N hAzN; rw [hc] at this; simp only [this]
  have f1 : F (z, N) = (N, c) := by rw [hF, hc]
  have f3 : F (c, z) = (z, N) := by have := T2 (z, N) hAzN; rwa [f1, f2] at this
  have f4 : F (N, z) = (z, d) := by rw [hF, hdd]
  have f5 : F (z, d) = (d, N) := by
    rw [hF]; have := tri N z (Asymm hAzN); rw [hdd] at this; simp only [this]
  have f6 : F (d, N) = (N, z) := by have := T2 (N, z) (Asymm hAzN); rwa [f4, f5] at this
  have g3 : τ z c = N := by have := congrArg Prod.snd f3; rwa [hF] at this
  have g2 : τ c N = z := by have := congrArg Prod.snd f2; rwa [hF] at this
  have g5 : τ d z = N := by have := congrArg Prod.snd f5; rwa [hF] at this
  have g6 : τ N d = z := by have := congrArg Prod.snd f6; rwa [hF] at this
  have r1 : rho τ z c = d := by unfold rho; rw [g3, if_pos DzN, hdd]
  have r2 : rho τ d z = N := by unfold rho; rw [g5, if_neg ndN]
  have r3 : rho τ N d = c := by unfold rho; rw [g6, if_pos DNz, hc]
  have r4 : rho τ c N = z := by unfold rho; rw [g2, if_neg ncz]
  set φ := r * reversal n with hφdef
  have q1 : ∀ x : Dart n, x.val = (c, z) → (φ x).val = (z, d) := by
    intro x hx; rw [hφ, hx]; simp only [r1]
  have q2 : ∀ x : Dart n, x.val = (z, d) → (φ x).val = (d, N) := by
    intro x hx; rw [hφ, hx]; simp only [r2]
  have q3 : ∀ x : Dart n, x.val = (d, N) → (φ x).val = (N, c) := by
    intro x hx; rw [hφ, hx]; simp only [r3]
  have q4 : ∀ x : Dart n, x.val = (N, c) → (φ x).val = (c, z) := by
    intro x hx; rw [hφ, hx]; simp only [r4]
  let InQ : Fin n × Fin n → Prop := fun p => p = (c, z) ∨ p = (z, d) ∨ p = (d, N) ∨ p = (N, c)
  have delpair : ∀ p : Fin n × Fin n, Del n p.1 p.2 → p = (z, N) ∨ p = (N, z) := by
    rintro ⟨u, v⟩ h
    simp only [Del] at h
    simp only [Prod.mk.injEq, Fin.ext_iff, hz, hN]
    omega
  have Lnq : ∀ x : Dart n, ¬ InQ x.val → (φ x).val = F x.val ∧ ¬ InQ (φ x).val := by
    intro x hx
    have hp := hd x
    have t := T2 x.val hp.1
    have hnd : ¬ Del n (F x.val).1 (F x.val).2 := by
      intro h
      rcases delpair _ h with e | e
      · rw [e, f1, f2] at t; exact hx (Or.inl t.symm)
      · rw [e, f4, f5] at t; exact hx (Or.inr (Or.inr (Or.inl t.symm)))
    have hval : (φ x).val = F x.val := by
      rw [hφ, hF]
      rw [hF] at hnd
      unfold rho
      rw [if_neg hnd]
    refine ⟨hval, fun hq => ?_⟩
    rw [hval] at hq
    rcases hq with e | e | e | e
    · rw [e, f3, f1] at t; exact hx (Or.inr (Or.inr (Or.inr t.symm)))
    · rw [e, f5, f6] at t; exact hp.2 (by rw [← t]; exact DNz)
    · rw [e, f6, f4] at t; exact hx (Or.inr (Or.inl t.symm))
    · rw [e, f2, f3] at t; exact hp.2 (by rw [← t]; exact DzN)
  obtain ⟨q, hqv⟩ : ∃ q : Dart n, q.val = (c, z) :=
    ⟨⟨(c, z), (cadj_iff hn3 _ _).2 ⟨by show A n c z; rw [← g2]; exact Anext (Asymm hANc), ncz⟩⟩,
      rfl⟩
  have e1 := q1 q hqv
  have e2 := q2 _ e1
  have e3 := q3 _ e2
  have e4 := q4 _ e3
  have h4 : (φ ^ 4) q = q := by
    apply Subtype.ext
    simp only [pow_succ, pow_zero, one_mul, Perm.mul_apply]
    rw [e4, hqv]
  have h1 : ∀ x, φ x ≠ x := by
    intro x e
    have h := congrArg (fun y : Dart n => y.val.1) e
    simp only [hφ] at h
    exact (hd x).1.1 h.symm
  have h2 : ∀ x, φ (φ x) ≠ x := by
    intro x e
    by_cases hx : InQ x.val
    · rcases hx with hx | hx | hx | hx
      · have h := q2 _ (q1 _ hx); rw [e, hx] at h
        have h' := congrArg (fun p : Fin n × Fin n => p.2.val) h
        simp only [hz, hN] at h'; omega
      · have h := q3 _ (q2 _ hx); rw [e, hx] at h
        have h' := congrArg (fun p : Fin n × Fin n => p.1.val) h
        simp only [hz, hN] at h'; omega
      · have h := q4 _ (q3 _ hx); rw [e, hx] at h
        have h' := congrArg (fun p : Fin n × Fin n => p.2.val) h
        simp only [hz, hN] at h'; omega
      · have h := q1 _ (q4 _ hx); rw [e, hx] at h
        have h' := congrArg (fun p : Fin n × Fin n => p.1.val) h
        simp only [hz, hN] at h'; omega
    · obtain ⟨v1, n1⟩ := Lnq x hx
      obtain ⟨v2, -⟩ := Lnq _ n1
      rw [e, v1] at v2
      have t := T2 x.val (hd x).1
      rw [← v2, hF] at t
      exact (hd x).1.1 (congrArg Prod.fst t).symm
  have h3 : ∀ x, ¬ φ.SameCycle q x → (φ ^ 3) x = x := by
    intro x hx
    by_cases hQ : InQ x.val
    · exfalso
      apply hx
      rcases hQ with h | h | h | h
      · refine ⟨((0 : ℕ) : ℤ), Subtype.ext ?_⟩
        rw [zpow_natCast, pow_zero, Perm.one_apply, hqv, h]
      · refine ⟨((1 : ℕ) : ℤ), Subtype.ext ?_⟩
        rw [zpow_natCast, pow_one, e1, h]
      · refine ⟨((2 : ℕ) : ℤ), Subtype.ext ?_⟩
        rw [zpow_natCast]
        simp only [pow_succ, pow_zero, one_mul, Perm.mul_apply]
        rw [e2, h]
      · refine ⟨((3 : ℕ) : ℤ), Subtype.ext ?_⟩
        rw [zpow_natCast]
        simp only [pow_succ, pow_zero, one_mul, Perm.mul_apply]
        rw [e3, h]
    · obtain ⟨v1, n1⟩ := Lnq x hQ
      obtain ⟨v2, n2⟩ := Lnq _ n1
      obtain ⟨v3, -⟩ := Lnq _ n2
      apply Subtype.ext
      have h33 : (φ ^ 3) x = φ (φ (φ x)) := by simp [pow_succ, Perm.mul_apply]
      rw [h33, v3, v2, v1]
      exact T2 x.val (hd x).1
  have hc4 := count_quad φ q h1 h2 h4 h3
  rw [dart_card hn] at hc4
  exact hc4
end CycSevenBridge
end

section
open Equiv

/-- `σ` is a rotation system of the graph `G` all of whose faces are triangles. -/
structure TriRot {V : Type} (G : V → V → Prop) (σ : V → Perm V) : Prop where
  cyc : ∀ v, (σ v).IsCycle
  supp : ∀ v u, σ v u ≠ u ↔ G v u
  tri : ∀ u v, G u v → σ (σ v u) v = u

namespace CycSeven

lemma ins_vals {V : Type} [DecidableEq V] (f : Perm V) {y x w : V} (h1 : f y = x) (h2 : f w = w)
    (hyx : y ≠ x) (hwx : w ≠ x) :
    (swap w x * f) y = w ∧ (swap w x * f) w = x ∧ ∀ a, a ≠ y → a ≠ w → (swap w x * f) a = f a := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Perm.mul_apply, h1, swap_apply_right]
  · rw [Perm.mul_apply, h2, swap_apply_left]
  · intro a hay haw
    rw [Perm.mul_apply]
    apply swap_apply_of_ne_of_ne
    · intro e; exact haw (f.injective (e.trans h2.symm))
    · intro e; exact hay (f.injective (e.trans h1.symm))

lemma ins_cyc {V : Type} [DecidableEq V] (f : Perm V) (hf : f.IsCycle) {y x w : V} (h1 : f y = x)
    (h2 : f w = w) (hyx : y ≠ x) (hwx : w ≠ x) : (swap w x * f).IsCycle := by
  obtain ⟨gy, gw, go⟩ := ins_vals f h1 h2 hyx hwx
  set g := swap w x * f with hg
  have hfx : f x ≠ x := fun e => hyx (f.injective (h1.trans e.symm))
  have hxy : Perm.SameCycle g x y := by
    have : Perm.SameCycle g y (g (g y)) :=
      Perm.sameCycle_apply_right.2 (Perm.sameCycle_apply_right.2 (Perm.SameCycle.refl g y))
    rw [gy, gw] at this
    exact this.symm
  have step : ∀ b, b ≠ w → (Perm.SameCycle g x b ↔ Perm.SameCycle g x (f b)) := by
    intro b hb
    by_cases e : b = y
    · subst e
      rw [h1]
      exact ⟨fun _ => Perm.SameCycle.refl g x, fun _ => hxy⟩
    · rw [← go b e hb]
      exact Perm.sameCycle_apply_right.symm
  have mov : ∀ i : ℤ, (f ^ i) x ≠ w := by
    intro i e
    have h3 : (f ^ i) (f x) = (f ^ i) x := by
      have : f ((f ^ i) x) = (f ^ i) x := by rw [e, h2]
      rw [← Perm.mul_apply, ← zpow_one_add, add_comm, zpow_add_one, Perm.mul_apply] at this
      exact this
    exact hfx ((f ^ i).injective h3)
  have all : ∀ i : ℤ, Perm.SameCycle g x ((f ^ i) x) := by
    intro i
    induction i using Int.induction_on with
    | zero => exact Perm.SameCycle.refl g x
    | succ n ih =>
      rw [add_comm, zpow_one_add, Perm.mul_apply]
      exact (step _ (mov _)).1 ih
    | pred n ih =>
      have e : f ((f ^ (-(n:ℤ) - 1)) x) = (f ^ (-(n:ℤ))) x := by
        rw [← Perm.mul_apply, ← zpow_one_add]
        congr 2
        ring
      apply (step _ (mov _)).2
      rw [e]
      exact ih
  refine ⟨x, ?_, ?_⟩
  · intro e
    by_cases hxw : x = y
    · exact hyx hxw.symm
    · rw [go x hxw hwx.symm] at e
      exact hfx e
  · intro b hb
    by_cases e : b = w
    · subst e
      have : Perm.SameCycle g b (g b) := Perm.sameCycle_apply_right.2 (Perm.SameCycle.refl g b)
      rw [gw] at this
      exact this.symm
    · have hfb : f b ≠ b := by
        by_cases e' : b = y
        · subst e'; rw [h1]; exact hyx.symm
        · rw [← go b e' e]; exact hb
      obtain ⟨i, hi⟩ := hf.sameCycle hfx hfb
      rw [← hi]
      exact all i

/-! ### Edits of one rotation, on labels -/

/-- `(true, p, x, s)`: delete `x` between `p` and `s`; `(false, p, w, x)`: insert `w` between `p` and `x`. -/
abbrev Op := Bool × ℕ × ℕ × ℕ

def step (K : List (ℕ × ℕ)) : Op → List (ℕ × ℕ)
  | (true, p, x, s) => K.map fun k => if k.1 = p then (p, s) else if k.1 = x then (x, x) else k
  | (false, p, w, x) => K.map fun k => if k.1 = p then (p, w) else if k.1 = w then (w, x) else k

def okS (K : List (ℕ × ℕ)) : Op → Prop
  | (true, p, x, s) => (p, x) ∈ K ∧ (x, s) ∈ K ∧ p ≠ x ∧ p ≠ s ∧ x ≠ s
  | (false, p, w, x) => (p, x) ∈ K ∧ (w, w) ∈ K ∧ p ≠ x ∧ w ≠ x

instance (K : List (ℕ × ℕ)) (o : Op) : Decidable (okS K o) := by
  rcases o with ⟨b, p, x, s⟩
  cases b <;> (unfold okS; infer_instance)

def run : List (ℕ × ℕ) → List Op → Option (List (ℕ × ℕ))
  | K, [] => some K
  | K, o :: os => if okS K o then run (step K o) os else none

/-- `g` is one cycle, has the values `K` on labels and agrees with `h` elsewhere. -/
structure Inv {V : Type} (N : ℕ) (e : ℕ → V) (h : V → V) (K : List (ℕ × ℕ)) (g : Perm V) : Prop where
  cyc : g.IsCycle
  bd : ∀ k ∈ K, k.1 < N ∧ k.2 < N
  val : ∀ k ∈ K, g (e k.1) = e k.2
  out : ∀ u, (∀ k ∈ K, u ≠ e k.1) → g u = h u

lemma step_inv {V : Type} [DecidableEq V] {N : ℕ} {e : ℕ → V} (he : ∀ i < N, ∀ j < N, e i = e j → i = j)
    {h : V → V} {K : List (ℕ × ℕ)} {g : Perm V} (I : Inv N e h K g) (o : Op) (ok : okS K o) :
    ∃ g', Inv N e h (step K o) g' := by
  rcases o with ⟨b, p, x, s⟩
  cases b
  · obtain ⟨h1, h2, h3, h4⟩ := ok
    have bp := (I.bd _ h1).1; have bx := (I.bd _ h2).1; have bs := (I.bd _ h1).2
    simp only at bp bx bs
    have v1 := I.val _ h1; have v2 := I.val _ h2
    simp only at v1 v2
    have n1 : e p ≠ e s := fun E => h3 (he _ bp _ bs E)
    have n2 : e x ≠ e s := fun E => h4 (he _ bx _ bs E)
    obtain ⟨a1, a2, a3⟩ := ins_vals g v1 v2 n1 n2
    refine ⟨swap (e x) (e s) * g, ins_cyc g I.cyc v1 v2 n1 n2, ?_, ?_, ?_⟩
    · intro k hk
      simp only [step, List.mem_map] at hk
      obtain ⟨k0, hk0, rfl⟩ := hk
      split_ifs
      · exact ⟨bp, bx⟩
      · exact ⟨bx, bs⟩
      · exact I.bd _ hk0
    · intro k hk
      simp only [step, List.mem_map] at hk
      obtain ⟨k0, hk0, rfl⟩ := hk
      split_ifs with c1 c2
      · exact a1
      · exact a2
      · rw [a3 _ (fun E => c1 (he _ (I.bd _ hk0).1 _ bp E)) (fun E => c2 (he _ (I.bd _ hk0).1 _ bx E))]
        exact I.val _ hk0
    · intro u hu
      have key : ∀ k ∈ K, u ≠ e k.1 := by
        intro k hk
        have := hu _ (List.mem_map.2 ⟨k, hk, rfl⟩)
        split_ifs at this with c1 c2
        · rw [c1]; exact this
        · rw [c2]; exact this
        · exact this
      rw [a3 u (key _ h1) (key _ h2)]
      exact I.out u key
  · obtain ⟨h1, h2, h3, h4, h5⟩ := ok
    have bp := (I.bd _ h1).1; have bx := (I.bd _ h1).2; have bs := (I.bd _ h2).2
    simp only at bp bx bs
    have v1 := I.val _ h1; have v2 := I.val _ h2
    simp only at v1 v2
    have n1 : e p ≠ e s := fun E => h4 (he _ bp _ bs E)
    have n2 : e x ≠ e s := fun E => h5 (he _ bx _ bs E)
    have n3 : e p ≠ e x := fun E => h3 (he _ bp _ bx E)
    have a1 : (swap (e x) (e s) * g) (e p) = e s := by rw [Perm.mul_apply, v1, swap_apply_left]
    have a2 : (swap (e x) (e s) * g) (e x) = e x := by rw [Perm.mul_apply, v2, swap_apply_right]
    have a3 : ∀ a, a ≠ e p → a ≠ e x → (swap (e x) (e s) * g) a = g a := by
      intro a c1 c2
      rw [Perm.mul_apply]
      apply swap_apply_of_ne_of_ne
      · intro E; exact c1 (g.injective (E.trans v1.symm))
      · intro E; exact c2 (g.injective (E.trans v2.symm))
    have hc : (swap (e x) (e s) * g).IsCycle := by
      have c1 : g (e x) ≠ e x := by rw [v2]; exact n2.symm
      have c2 : g (g (e x)) ≠ e x := by
        intro E
        rw [v2, ← v1] at E
        exact n1 (g.injective E).symm
      have := I.cyc.swap_mul c1 c2
      rwa [v2] at this
    refine ⟨swap (e x) (e s) * g, hc, ?_, ?_, ?_⟩
    · intro k hk
      simp only [step, List.mem_map] at hk
      obtain ⟨k0, hk0, rfl⟩ := hk
      split_ifs
      · exact ⟨bp, bs⟩
      · exact ⟨bx, bx⟩
      · exact I.bd _ hk0
    · intro k hk
      simp only [step, List.mem_map] at hk
      obtain ⟨k0, hk0, rfl⟩ := hk
      split_ifs with c1 c2
      · exact a1
      · exact a2
      · rw [a3 _ (fun E => c1 (he _ (I.bd _ hk0).1 _ bp E)) (fun E => c2 (he _ (I.bd _ hk0).1 _ bx E))]
        exact I.val _ hk0
    · intro u hu
      have key : ∀ k ∈ K, u ≠ e k.1 := by
        intro k hk
        have := hu _ (List.mem_map.2 ⟨k, hk, rfl⟩)
        split_ifs at this with c1 c2
        · rw [c1]; exact this
        · rw [c2]; exact this
        · exact this
      rw [a3 u (key _ h1) (key _ h2)]
      exact I.out u key

lemma run_inv {V : Type} [DecidableEq V] {N : ℕ} {e : ℕ → V} (he : ∀ i < N, ∀ j < N, e i = e j → i = j)
    {h : V → V} (os : List Op) : ∀ {K K' : List (ℕ × ℕ)} {g : Perm V}, Inv N e h K g → run K os = some K' →
    ∃ g', Inv N e h K' g' := by
  induction os with
  | nil => intro K K' g I r; simp only [run, Option.some.injEq] at r; exact ⟨g, r ▸ I⟩
  | cons o os ih =>
    intro K K' g I r
    simp only [run] at r
    split_ifs at r with c
    obtain ⟨g', I'⟩ := step_inv he I o c
    exact ih I' r

/-! ### The patch -/

abbrev Cor := ℕ × ℕ × ℕ

def key (C : List Cor) (a b : ℕ) : Prop := ∃ t ∈ C, t.1 = a ∧ t.2.1 = b
instance (C : List Cor) (a b : ℕ) : Decidable (key C a b) := by unfold key; infer_instance

/-- Values of the rotation at `a` on its labelled neighbours before the patch. -/
def K0 (C0 C1 : List Cor) (a : ℕ) : List (ℕ × ℕ) :=
  (C0.filter fun t => t.1 = a).map (fun t => t.2) ++
  ((C1.filter fun t => t.1 = a ∧ ¬ key C0 t.1 t.2.1).map fun t => (t.2.1, t.2.1))

/-- The combinatorial conditions on the corners removed (`C0`) and added (`C1`). -/
structure Chk (N : ℕ) (C0 C1 : List Cor) (new del : List (ℕ × ℕ)) : Prop where
  b0 : ∀ t ∈ C0, t.1 < N ∧ t.2.1 < N ∧ t.2.2 < N ∧ t.2.1 ≠ t.2.2
  b1 : ∀ t ∈ C1, t.1 < N ∧ t.2.1 < N ∧ t.2.2 < N ∧ t.2.1 ≠ t.2.2 ∧ t.1 ≠ t.2.1
  r0 : ∀ t ∈ C0, (t.2.1, t.2.2, t.1) ∈ C0
  r1 : ∀ t ∈ C1, (t.2.1, t.2.2, t.1) ∈ C1
  u1 : ∀ t ∈ C1, ∀ t' ∈ C1, t.1 = t'.1 → t.2.1 = t'.2.1 → t.2.2 = t'.2.2
  k3 : ∀ t ∈ C1, key C1 t.1 t.2.2 ∨ (¬ key C0 t.1 t.2.2 ∧ key C0 t.2.2 t.1)
  k4 : ∀ t ∈ C0, ¬ key C1 t.1 t.2.1 → key C0 t.2.1 t.1
  n1 : ∀ t ∈ C1, ¬ key C0 t.1 t.2.1 → (t.1, t.2.1) ∈ new
  n2 : ∀ p ∈ new, key C1 p.1 p.2 ∧ ¬ key C0 p.1 p.2
  d1 : ∀ t ∈ C0, ¬ key C1 t.1 t.2.1 → (t.1, t.2.1) ∈ del
  d2 : ∀ p ∈ del, key C0 p.1 p.2 ∧ ¬ key C1 p.1 p.2

/-- The edits `os` turn the values `K` at the label `a` into those of the patched rotation. -/
def fin (C0 C1 : List Cor) (a : ℕ) (K : List (ℕ × ℕ)) (os : List Op) : Prop :=
  match run K os with
  | none => False
  | some K' => (∀ k ∈ K', (a, k.1, k.2) ∈ C1 ∨ (k.1 = k.2 ∧ ¬ key C1 a k.1 ∧ key C0 a k.1)) ∧
      (∀ t ∈ C0, t.1 = a → t.2.1 ∈ K'.map Prod.fst) ∧ (∀ t ∈ C1, t.1 = a → t.2.1 ∈ K'.map Prod.fst)

instance (C0 C1 : List Cor) (a : ℕ) (K : List (ℕ × ℕ)) (os : List Op) : Decidable (fin C0 C1 a K os) := by
  unfold fin
  cases run K os <;> infer_instance

theorem patch {V : Type} [Finite V] [DecidableEq V] (G : V → V → Prop) (f : V → V → V)
    (Gs : ∀ v u, G v u → G u v) (Gi : ∀ v, ¬ G v v) (hG : ∀ v u, G v u → G v (f v u) ∧ f v u ≠ u ∧ f (f v u) v = u)
    (hi : ∀ v u, ¬ G v u → f v u = u) (bc : ∀ v, ∃ g : Perm V, g.IsCycle ∧ ∀ u, g u = f v u)
    (N : ℕ) (e : ℕ → V) (he : ∀ i < N, ∀ j < N, e i = e j → i = j)
    (C0 C1 : List Cor) (new del : List (ℕ × ℕ)) (ck : Chk N C0 C1 new del)
    (hold : ∀ t ∈ C0, f (e t.1) (e t.2.1) = e t.2.2) (hnew : ∀ p ∈ new, ¬ G (e p.1) (e p.2))
    (hv : ℕ) (Kh : List (ℕ × ℕ)) (hh : ∃ g, Inv N e (f (e hv)) Kh g)
    (os : ℕ → List Op)
    (fc : ∀ a < N, fin C0 C1 a (if a = hv then Kh else K0 C0 C1 a) (os a)) :
    ∃ σ : V → Perm V, TriRot (fun v u => (G v u ∧ ∀ p ∈ del, ¬ (v = e p.1 ∧ u = e p.2)) ∨
      ∃ p ∈ new, v = e p.1 ∧ u = e p.2) σ := by
  classical
  -- the patched successor function
  have ex : ∃ F : V → V → V, (∀ t ∈ C1, F (e t.1) (e t.2.1) = e t.2.2) ∧
      (∀ t ∈ C0, ¬ key C1 t.1 t.2.1 → F (e t.1) (e t.2.1) = e t.2.1) ∧
      (∀ v u, (∀ t ∈ C1, ¬ (v = e t.1 ∧ u = e t.2.1)) → (∀ t ∈ C0, ¬ (v = e t.1 ∧ u = e t.2.1)) → F v u = f v u) := by
    refine ⟨fun v u => if h : ∃ t ∈ C1, v = e t.1 ∧ u = e t.2.1 then e h.choose.2.2
      else if ∃ t ∈ C0, v = e t.1 ∧ u = e t.2.1 then u else f v u, ?_, ?_, ?_⟩
    · intro t ht
      have h : ∃ t' ∈ C1, e t.1 = e t'.1 ∧ e t.2.1 = e t'.2.1 := ⟨t, ht, rfl, rfl⟩
      simp only [dif_pos h]
      obtain ⟨m, a, b⟩ := h.choose_spec
      have b1 := ck.b1 _ ht; have b2 := ck.b1 _ m
      rw [ck.u1 _ ht _ m (he _ b1.1 _ b2.1 a) (he _ b1.2.1 _ b2.2.1 b)]
    · intro t ht hk
      have h : ¬ ∃ t' ∈ C1, e t.1 = e t'.1 ∧ e t.2.1 = e t'.2.1 := by
        rintro ⟨t', m, a, b⟩
        have b1 := ck.b0 _ ht; have b2 := ck.b1 _ m
        exact hk ⟨t', m, (he _ b1.1 _ b2.1 a).symm, (he _ b1.2.1 _ b2.2.1 b).symm⟩
      have h' : ∃ t' ∈ C0, e t.1 = e t'.1 ∧ e t.2.1 = e t'.2.1 := ⟨t, ht, rfl, rfl⟩
      simp only [dif_neg h, if_pos h']
    · intro v u h1 h2
      have h : ¬ ∃ t' ∈ C1, v = e t'.1 ∧ u = e t'.2.1 := fun ⟨t, m, a⟩ => h1 t m a
      have h' : ¬ ∃ t' ∈ C0, v = e t'.1 ∧ u = e t'.2.1 := fun ⟨t, m, a⟩ => h2 t m a
      simp only [dif_neg h, if_neg h']
  obtain ⟨F, F1, F0, Fo⟩ := ex
  have kd : ∀ C : List Cor, ∀ v u, (∃ t ∈ C, v = e t.1 ∧ u = e t.2.1) ∨ (∀ t ∈ C, ¬ (v = e t.1 ∧ u = e t.2.1)) := by
    intro C v u
    by_cases h : ∃ t ∈ C, v = e t.1 ∧ u = e t.2.1
    · exact .inl h
    · exact .inr fun t m a => h ⟨t, m, a⟩
  have F1ne : ∀ t ∈ C1, F (e t.1) (e t.2.1) ≠ e t.2.1 := by
    intro t ht E
    have b := ck.b1 _ ht
    rw [F1 t ht] at E
    exact b.2.2.2.1 (he _ b.2.2.1 _ b.2.1 E).symm
  have G0' : ∀ t ∈ C0, G (e t.1) (e t.2.1) := by
    intro t ht
    by_contra h
    have h1 := hold _ ht
    rw [hi _ _ h] at h1
    have b := ck.b0 _ ht
    exact b.2.2.2 (he _ b.2.1 _ b.2.2.1 h1)
  have k0G : ∀ a b, key C0 a b → G (e a) (e b) := by
    rintro a b ⟨t, ht, rfl, rfl⟩; exact G0' t ht
  have finj : ∀ v u u', G v u → G v u' → f v u = f v u' → u = u' := by
    intro v u u' h h' E
    rw [← (hG _ _ h).2.2, E, (hG _ _ h').2.2]
  -- a new corner that was not an old one is a new edge
  have c1n : ∀ t ∈ C1, key C0 t.1 t.2.1 ∨ ¬ G (e t.1) (e t.2.1) := by
    intro t ht
    by_cases c : key C0 t.1 t.2.1
    · exact .inl c
    · exact .inr (hnew _ (ck.n1 _ ht c))
  -- moved points: the value moves too, and the face closes
  have M : ∀ v u, F v u ≠ u → F v (F v u) ≠ F v u ∧ F (F v u) v = u := by
    intro v u h
    rcases kd C1 v u with ⟨t, ht, rfl, rfl⟩ | k1
    · have r := ck.r1 _ (ck.r1 _ ht)
      have g3 := F1 _ r
      simp only at g3
      rw [F1 t ht]
      refine ⟨?_, g3⟩
      rcases ck.k3 _ ht with ⟨t', m, a, b⟩ | ⟨a, b⟩
      · have := F1ne _ m
        rwa [a, b] at this
      · have gg := Gs _ _ (k0G _ _ b)
        have bt := ck.b1 _ ht
        rw [Fo]
        · exact (hG _ _ gg).2.1
        · rintro t' m ⟨x, y⟩
          have bt' := ck.b1 _ m
          have ex := he _ bt.1 _ bt'.1 x
          have ey := he _ bt.2.2.1 _ bt'.2.1 y
          rcases c1n _ m with c | c
          · rw [← ex, ← ey] at c; exact a c
          · rw [← ex, ← ey] at c; exact c gg
        · rintro t' m ⟨x, y⟩
          have bt' := ck.b0 _ m
          exact a ⟨t', m, (he _ bt.1 _ bt'.1 x).symm, (he _ bt.2.2.1 _ bt'.2.1 y).symm⟩
    · rcases kd C0 v u with ⟨t, ht, rfl, rfl⟩ | k0
      · exfalso
        apply h
        exact F0 t ht (fun ⟨t', m, a, b⟩ => k1 t' m ⟨by rw [a], by rw [b]⟩)
      · have E := Fo v u k1 k0
        rw [E] at h ⊢
        have g : G v u := by by_contra c; exact h (hi _ _ c)
        obtain ⟨g1, g2, g3⟩ := hG _ _ g
        -- `(v, u)` is not an old corner, so neither is the next one
        have old : ∀ t ∈ C0, ¬ (f v u = e t.1 ∧ v = e t.2.1) := by
          rintro t m ⟨a, b⟩
          have h1 := hold _ m
          rw [← a, ← b, g3] at h1
          exact k0 _ (ck.r0 _ m) ⟨b, h1⟩
        constructor
        · rcases kd C1 v (f v u) with ⟨t, m, a, b⟩ | q1
          · rw [b, a]; exact F1ne _ m
          · rcases kd C0 v (f v u) with ⟨t, m, a, b⟩ | q0
            · exfalso
              have nk : ¬ key C1 t.1 t.2.1 := by
                rintro ⟨t', m', x, y⟩
                exact q1 t' m' ⟨by rw [a, x], by rw [b, y]⟩
              obtain ⟨t', m', x, y⟩ := ck.k4 _ m nk
              exact old t' m' ⟨by rw [b, x], by rw [a, y]⟩
            · rw [Fo _ _ q1 q0]; exact (hG _ _ g1).2.1
        · rw [Fo _ _ ?_ old]
          · exact g3
          · rintro t m ⟨a, b⟩
            rcases c1n _ m with ⟨t', m', x, y⟩ | c
            · exact old t' m' ⟨by rw [a, x], by rw [b, y]⟩
            · rw [← a, ← b] at c; exact c (Gs _ _ g1)
  have Finj : ∀ v, Function.Injective (F v) := by
    intro v u u' E
    by_cases h : F v u = u
    · by_cases h' : F v u' = u'
      · rw [← h, E, h']
      · exfalso
        have := (M _ _ h').1
        rw [← E, h] at this
        exact this h
    · by_cases h' : F v u' = u'
      · exfalso
        have := (M _ _ h).1
        rw [E, h'] at this
        exact this h'
      · rw [← (M _ _ h).2, E, (M _ _ h').2]
  have Fi : ∀ v, F v v = v := by
    intro v
    by_contra h
    rcases kd C1 v v with ⟨t, m, x, y⟩ | k1
    · have b := ck.b1 _ m
      exact b.2.2.2.2 (he _ b.1 _ b.2.1 (by rw [← x, ← y]))
    · rcases kd C0 v v with ⟨t, m, x, y⟩ | k0
      · have := G0' _ m
        rw [← x, ← y] at this
        exact Gi _ this
      · rw [Fo _ _ k1 k0] at h
        exact h (hi _ _ (Gi v))
  have Fs : ∀ v u, F v u ≠ u → F u v ≠ v := by
    intro v u h
    obtain ⟨a, b⟩ := M _ _ h
    have n1 : u ≠ v := by rintro rfl; exact h (Fi _)
    have n2 : v ≠ F v u := by intro E; rw [← E] at a; exact a (Fi v)
    have h2 : F (F v u) v ≠ v := by rw [b]; exact n1
    obtain ⟨_, d⟩ := M _ _ h2
    rw [b] at d
    have h3 : F u (F v u) ≠ F v u := by rw [d]; exact n2
    have := (M _ _ h3).1
    rwa [d] at this
  let σ : V → Perm V := fun v => Equiv.ofBijective (F v) (Finite.injective_iff_bijective.1 (Finj v))
  have hσ : ∀ v u, σ v u = F v u := fun v u => rfl
  have supp : ∀ v u, σ v u ≠ u ↔ ((G v u ∧ ∀ p ∈ del, ¬ (v = e p.1 ∧ u = e p.2)) ∨
      ∃ p ∈ new, v = e p.1 ∧ u = e p.2) := by
    intro v u
    rw [hσ]
    constructor
    · intro h
      rcases kd C1 v u with ⟨t, m, x, y⟩ | k1
      · rcases c1n _ m with c | c
        · left
          refine ⟨by rw [x, y]; exact k0G _ _ c, ?_⟩
          rintro p mp ⟨x', y'⟩
          obtain ⟨⟨t', m', a, b⟩, d⟩ := ck.d2 _ mp
          have b1 := ck.b0 _ m'; have b2 := ck.b1 _ m
          apply d
          refine ⟨t, m, ?_, ?_⟩
          · rw [← a]; exact he _ b2.1 _ b1.1 (by rw [a, ← x, x'])
          · rw [← b]; exact he _ b2.2.1 _ b1.2.1 (by rw [b, ← y, y'])
        · right
          refine ⟨(t.1, t.2.1), ck.n1 _ m (fun k => c (k0G _ _ k)), x, y⟩
      · rcases kd C0 v u with ⟨t, m, x, y⟩ | k0
        · exfalso
          apply h
          rw [x, y]
          exact F0 t m (fun ⟨t', m', a, b⟩ => k1 t' m' ⟨by rw [a, x], by rw [b, y]⟩)
        · left
          rw [Fo _ _ k1 k0] at h
          refine ⟨by by_contra c; exact h (hi _ _ c), ?_⟩
          rintro p mp ⟨x', y'⟩
          obtain ⟨⟨t', m', a, b⟩, d⟩ := ck.d2 _ mp
          exact k0 t' m' ⟨by rw [a, x'], by rw [b, y']⟩
    · rintro (⟨h, hd⟩ | ⟨p, mp, x, y⟩)
      · rcases kd C1 v u with ⟨t, m, x, y⟩ | k1
        · rw [x, y]; exact F1ne _ m
        · rcases kd C0 v u with ⟨t, m, x, y⟩ | k0
          · exact absurd ⟨x, y⟩ (hd _ (ck.d1 _ m (fun ⟨t', m', a, b⟩ => k1 t' m' ⟨by rw [a, x], by rw [b, y]⟩)))
          · rw [Fo _ _ k1 k0]; exact (hG _ _ h).2.1
      · obtain ⟨⟨t, m, a, b⟩, _⟩ := ck.n2 _ mp
        rw [x, y, ← a, ← b]; exact F1ne _ m
  refine ⟨σ, ?_, supp, ?_⟩
  · intro v
    by_cases h : ∃ a < N, v = e a
    · obtain ⟨a, ha, rfl⟩ := h
      -- the starting values
      have start : ∃ g, Inv N e (f (e a)) (if a = hv then Kh else K0 C0 C1 a) g := by
        split_ifs with c
        · rw [c]; exact hh
        · obtain ⟨g, gc, gv⟩ := bc (e a)
          refine ⟨g, gc, ?_, ?_, fun u _ => gv u⟩
          · intro k hk
            simp only [K0, List.mem_append, List.mem_map, List.mem_filter, decide_eq_true_eq] at hk
            rcases hk with ⟨t, ⟨m, _⟩, rfl⟩ | ⟨t, ⟨m, _⟩, rfl⟩
            · exact ⟨(ck.b0 _ m).2.1, (ck.b0 _ m).2.2.1⟩
            · exact ⟨(ck.b1 _ m).2.1, (ck.b1 _ m).2.1⟩
          · intro k hk
            simp only [K0, List.mem_append, List.mem_map, List.mem_filter, decide_eq_true_eq] at hk
            rcases hk with ⟨t, ⟨m, x⟩, rfl⟩ | ⟨t, ⟨m, x, y⟩, rfl⟩
            · rw [gv, ← x]; exact hold _ m
            · rw [gv]
              have := hnew _ (ck.n1 _ m y)
              simp only [x] at this
              exact hi _ _ this
      obtain ⟨g, I⟩ := start
      have c := fc a ha
      unfold fin at c
      split at c
      · exact c.elim
      · rename_i K' r
        obtain ⟨c1, c2, c3⟩ := c
        obtain ⟨g', I'⟩ := run_inv he _ I r
        have : σ (e a) = g' := by
          ext u
          rw [hσ]
          by_cases hk : ∃ k ∈ K', u = e k.1
          · obtain ⟨k, m, rfl⟩ := hk
            rw [I'.val _ m]
            rcases c1 _ m with x | ⟨x, y, z⟩
            · exact F1 _ x
            · obtain ⟨t, mt, p, q⟩ := z
              rw [← x]
              have := F0 t mt (by rw [p, q]; exact y)
              rwa [p, q] at this
          · have hk' : ∀ k ∈ K', u ≠ e k.1 := fun k m E => hk ⟨k, m, E⟩
            rw [I'.out _ hk']
            apply Fo
            · rintro t m ⟨x, y⟩
              have := c3 t m (he _ ha _ (ck.b1 _ m).1 x).symm
              obtain ⟨k, mk, E⟩ := List.mem_map.1 this
              exact hk' k mk (by rw [y, E])
            · rintro t m ⟨x, y⟩
              have := c2 t m (he _ ha _ (ck.b0 _ m).1 x).symm
              obtain ⟨k, mk, E⟩ := List.mem_map.1 this
              exact hk' k mk (by rw [y, E])
        rw [this]
        exact I'.cyc
    · obtain ⟨g, gc, gv⟩ := bc v
      have : σ v = g := by
        ext u
        rw [hσ, gv]
        exact Fo _ _ (fun t m x => h ⟨_, (ck.b1 _ m).1, x.1⟩) (fun t m x => h ⟨_, (ck.b0 _ m).1, x.1⟩)
      rw [this]; exact gc
  · intro u v h
    have h' : F v u ≠ u := Fs _ _ ((supp u v).2 h)
    exact (M _ _ h').2

end CycSeven
end

section
open Equiv
namespace CycSeven

/-- `i + y` modulo `m`. -/
def up (m i y : ℕ) : ℕ := if i + y < m then i + y else i + y - m
/-- `k - i` modulo `m`. -/
def df (m i k : ℕ) : ℕ := if i ≤ k then k - i else k + m - i

/-- Codes: `x < m` a ring vertex (or a ring difference), `m + j` the apex `j`. -/
def fB (m : ℕ) (ph D : ℕ → ℕ → ℕ) (v u : ℕ) : ℕ :=
  if v < m then
    let y := ph (v % 2) (if u < m then df m v u else u)
    if y < m then up m v y else y
  else if u < m then up m u (D (v - m) (u % 2)) else u

/-- Base graph: all pairs but ring neighbours and pairs of apexes. -/
def GB (m v u : ℕ) : Prop :=
  (v < m ∧ u < m ∧ v ≠ u ∧ v + 1 ≠ u ∧ u + 1 ≠ v ∧ ¬ (v = 0 ∧ u + 1 = m) ∧ ¬ (u = 0 ∧ v + 1 = m)) ∨
  (v < m ∧ m ≤ u) ∨ (m ≤ v ∧ u < m)

def dom (m x : ℕ) : Prop := (2 ≤ x ∧ x + 2 ≤ m) ∨ (m ≤ x ∧ x < m + 5)

/-- The face at the dart `x` of a ring vertex of parity `p` closes. -/
def FF (m : ℕ) (ph D : ℕ → ℕ → ℕ) (p x : ℕ) : Prop :=
  dom m (ph p x) ∧ ph p x ≠ x ∧
  (ph p x < m → x < m → ph ((p + ph p x) % 2) (m - ph p x) < m ∧
    (ph p x + ph ((p + ph p x) % 2) (m - ph p x) = x ∨
    ph p x + ph ((p + ph p x) % 2) (m - ph p x) = x + m)) ∧
  (ph p x < m → m ≤ x → ph ((p + ph p x) % 2) (m - ph p x) = x) ∧
  (m ≤ ph p x → x < m ∧ D (ph p x - m) p = x)

structure Bas (m : ℕ) (ph D : ℕ → ℕ → ℕ) : Prop where
  ev : m % 2 = 0
  big : 8 ≤ m
  z : ∀ p x, ¬ dom m x → ph p x = x
  F : ∀ p < 2, ∀ x, dom m x → FF m ph D p x
  A : ∀ j < 5, ∀ p < 2, 2 ≤ D j p ∧ D j p + 2 ≤ m ∧ D j p % 2 = 1 ∧ ph ((p + D j p) % 2) (m + j) = m - D j p
  S : ∀ j < 5, Nat.gcd (D j 0 + D j 1) m = 2
  C : ∀ p < 2, ∀ R : ℕ → ℕ → Prop, Equivalence R → (∀ x, dom m x → R x (ph p x)) →
    ∀ x y, dom m x → dom m y → R x y

/-- One face gives three rows of `FF`. -/
lemma tri3 {m : ℕ} {ph D : ℕ → ℕ → ℕ} (ev : m % 2 = 0) {p1 p2 p3 x1 y1 x2 y2 x3 y3 : ℕ}
    (h : ph p1 x1 = y1 ∧ ph p2 x2 = y2 ∧ ph p3 x3 = y3)
    (hp : p1 < 2 ∧ p2 = (p1 + x1) % 2 ∧ p3 = (p1 + y1) % 2)
    (hx : 2 ≤ x1 ∧ x1 + 2 ≤ m ∧ 2 ≤ y1 ∧ y1 + 2 ≤ m ∧ 2 ≤ x2 ∧ x2 + 2 ≤ m)
    (hr : y2 = m - x1 ∧ x3 = m - y1 ∧ y3 = m - x2 ∧ (x1 + x2 = y1 ∨ x1 + x2 = y1 + m)) :
    FF m ph D p1 x1 ∧ FF m ph D p2 x2 ∧ FF m ph D p3 x3 := by
  obtain ⟨h1, h2, h3⟩ := h
  obtain ⟨a, b, c⟩ := hp
  obtain ⟨r1, r2, r3, r4⟩ := hr
  refine ⟨?_, ?_, ?_⟩
  · unfold FF
    rw [h1, ← c, ← r2, h3]
    refine ⟨.inl (by omega), by omega, fun _ _ => by omega, fun _ _ => by omega, fun _ => by omega⟩
  · unfold FF
    have e : (p2 + y2) % 2 = p1 := by omega
    have e' : m - y2 = x1 := by omega
    rw [h2, e, e', h1]
    refine ⟨.inl (by omega), by omega, fun _ _ => by omega, fun _ _ => by omega, fun _ => by omega⟩
  · unfold FF
    have e : (p3 + y3) % 2 = p2 := by omega
    have e' : m - y3 = x2 := by omega
    rw [h3, e, e', h2]
    refine ⟨.inl (by omega), by omega, fun _ _ => by omega, fun _ _ => by omega, fun _ => by omega⟩

/-- The same for the face at the apex `j`. -/
lemma tri2 {m : ℕ} {ph D : ℕ → ℕ → ℕ} (ev : m % 2 = 0) {j p d p' : ℕ} (hj : j < 5)
    (h : ph p d = m + j ∧ ph p' (m + j) = m - d) (hD : D j p = d)
    (hp : p < 2 ∧ p' = (p + d) % 2) (hx : 2 ≤ d ∧ d + 2 ≤ m) :
    FF m ph D p d ∧ FF m ph D p' (m + j) := by
  obtain ⟨h1, h2⟩ := h
  constructor
  · unfold FF
    rw [h1]
    refine ⟨.inr (by omega), by omega, fun _ _ => by omega, fun _ _ => by omega, fun _ => ⟨by omega, ?_⟩⟩
    rw [Nat.add_sub_cancel_left]; exact hD
  · unfold FF
    have e : (p' + (m - d)) % 2 = p := by omega
    have e' : m - (m - d) = d := by omega
    rw [h2, e, e', h1]
    refine ⟨.inl (by omega), by omega, fun _ _ => by omega, fun _ _ => rfl, fun _ => by omega⟩

lemma arith1 (m v u y z : ℕ) (hv : v < m) (hu : u < m) (hz : z < m) (hy : 2 ≤ y ∧ y + 2 ≤ m)
    (f : y + z = df m v u ∨ y + z = df m v u + m) : up m (up m v y) z = u := by
  unfold up df at *; split_ifs at * <;> omega

lemma arith2 (m x d : ℕ) (hx : x < m) (hd : d < m) : up m x d = (x + d) % m := by
  unfold up; split_ifs with c
  · rw [Nat.mod_eq_of_lt c]
  · rw [Nat.mod_eq_sub_mod (show m ≤ x + d by omega), Nat.mod_eq_of_lt (show x + d - m < m by omega)]

/-- `gcd = 2` from a Bezout relation with a small constant. -/
lemma gcd_two {S m : ℕ} (A B c : ℕ) (hc : 1 ≤ c ∧ c ≤ 20) (h : A*S = B*m + c ∨ B*m = A*S + c)
    (h2 : S % 2 = 0 ∧ m % 4 = 2) (h3 : m % 3 ≠ 0 ∧ (c = 2 ∨ c = 6 ∨ c = 18)) : Nat.gcd S m = 2 := by
  have g1 := Nat.gcd_dvd_left S m
  have g2 := Nat.gcd_dvd_right S m
  have g3 : 2 ∣ Nat.gcd S m := Nat.dvd_gcd (by omega) (by omega)
  have g4 : Nat.gcd S m ∣ c := by
    rcases h with h | h
    · exact (Nat.dvd_add_right (g2.mul_left B)).1 (h ▸ g1.mul_left A)
    · exact (Nat.dvd_add_right (g1.mul_left A)).1 (h ▸ g2.mul_left B)
  have g5 := Nat.le_of_dvd (by omega) g4
  generalize Nat.gcd S m = g at *
  have : g ≤ 18 := by omega
  interval_cases g <;> omega

section
variable {m : ℕ} {ph D : ℕ → ℕ → ℕ} (B : Bas m ph D)
include B

lemma fB_ring {v u : ℕ} (hv : v < m) (hu : u < m) : fB m ph D v u =
    if ph (v%2) (df m v u) < m then up m v (ph (v%2) (df m v u)) else ph (v%2) (df m v u) := by
  unfold fB; simp only [if_pos hv, if_pos hu]
lemma fB_ra {v u : ℕ} (hv : v < m) (hu : m ≤ u) : fB m ph D v u =
    if ph (v%2) u < m then up m v (ph (v%2) u) else ph (v%2) u := by
  unfold fB; simp only [if_pos hv, if_neg (not_lt.2 hu)]
lemma fB_ar {v u : ℕ} (hv : m ≤ v) (hu : u < m) : fB m ph D v u = up m u (D (v - m) (u % 2)) := by
  unfold fB; simp only [if_neg (not_lt.2 hv), if_pos hu]
lemma fB_aa {v u : ℕ} (hv : m ≤ v) (hu : m ≤ u) : fB m ph D v u = u := by
  unfold fB; simp only [if_neg (not_lt.2 hv), if_neg (not_lt.2 hu)]

omit B in
lemma GB_df {v u : ℕ} (hm : 8 ≤ m) (hv : v < m) (hu : u < m) : GB m v u ↔ dom m (df m v u) := by
  unfold GB dom df; split_ifs <;> omega

omit B in
lemma GB_symm {v u : ℕ} (h : GB m v u) : GB m u v := by unfold GB at *; omega

omit B in
lemma GB_irr {v : ℕ} : ¬ GB m v v := by unfold GB; omega

lemma fB_id {v u : ℕ} (hv : v < m + 5) (hu : u < m + 5) (h : ¬ GB m v u) : fB m ph D v u = u := by
  have big := B.big
  by_cases c : v < m
  · by_cases c' : u < m
    · rw [GB_df big c c'] at h
      rw [fB_ring B c c', B.z _ _ h]
      unfold up df; split_ifs <;> omega
    · exact absurd (Or.inr (Or.inl ⟨c, by omega⟩)) h
  · by_cases c' : u < m
    · exact absurd (Or.inr (Or.inr ⟨by omega, c'⟩)) h
    · exact fB_aa B (by omega) (by omega)

/-- The rotation moves neighbours to neighbours and every face is a triangle. -/
lemma fB_tri {v u : ℕ} (hv : v < m + 5) (hu : u < m + 5) (h : GB m v u) :
    fB m ph D v u < m + 5 ∧ GB m v (fB m ph D v u) ∧ fB m ph D v u ≠ u ∧
      fB m ph D (fB m ph D v u) v = u := by
  have big := B.big; have ev := B.ev
  by_cases c : v < m
  · have hp : v % 2 < 2 := Nat.mod_lt _ (by omega)
    by_cases c' : u < m
    · have hd := (GB_df big c c').1 h
      have dl : df m v u < m := by unfold df; split_ifs <;> omega
      obtain ⟨f1, f2, f3, f4, f5⟩ := B.F _ hp _ hd
      rw [fB_ring B c c']
      set y := ph (v%2) (df m v u) with hy
      by_cases cy : y < m
      · rw [if_pos cy]
        have w : up m v y < m := by unfold up; split_ifs <;> omega
        have dy : 2 ≤ y ∧ y + 2 ≤ m := by unfold dom at f1; omega
        have g : GB m v (up m v y) := by unfold GB up; split_ifs <;> omega
        have d2 : df m (up m v y) v = m - y := by unfold df up; split_ifs <;> omega
        have p2 : up m v y % 2 = (v % 2 + y) % 2 := by unfold up; split_ifs <;> omega
        have f := f3 cy dl
        have f' := (B.F _ (Nat.mod_lt (v%2+y) (by omega)) (m - y) (.inl (by omega))).1
        refine ⟨by omega, g, ?_, ?_⟩
        · intro E; apply f2
          have : df m v (up m v y) = y := by unfold df up; split_ifs <;> omega
          rw [← this, E]
        · rw [fB_ring B w c, d2, p2]
          set z := ph ((v%2+y)%2) (m-y) with hz
          have zl : z < m := f.1
          rw [if_pos zl]
          exact arith1 m v u y z c c' zl dy f.2
      · rw [if_neg cy]
        obtain ⟨_, f⟩ := f5 (by omega)
        have : y < m + 5 := by unfold dom at f1; omega
        refine ⟨this, .inr (.inl ⟨c, by omega⟩), by omega, ?_⟩
        rw [fB_ar B (by omega) c, f]
        unfold up df; split_ifs <;> omega
    · have hd : dom m u := .inr (by omega)
      obtain ⟨f1, f2, f3, f4, f5⟩ := B.F _ hp _ hd
      rw [fB_ra B c (by omega)]
      set y := ph (v%2) u with hy
      have cy : y < m := by by_contra cy; exact absurd (f5 (by omega)).1 c'
      rw [if_pos cy]
      have w : up m v y < m := by unfold up; split_ifs <;> omega
      have dy : 2 ≤ y ∧ y + 2 ≤ m := by unfold dom at f1; omega
      have g : GB m v (up m v y) := by unfold GB up; split_ifs <;> omega
      have d2 : df m (up m v y) v = m - y := by unfold df up; split_ifs <;> omega
      have p2 : up m v y % 2 = (v % 2 + y) % 2 := by unfold up; split_ifs <;> omega
      refine ⟨by omega, g, by omega, ?_⟩
      rw [fB_ring B w c, d2, p2, f4 cy (by omega), if_neg c']
  · have c' : u < m := by unfold GB at h; omega
    have hp : u % 2 < 2 := Nat.mod_lt _ (by omega)
    obtain ⟨a1, a2, a3, a4⟩ := B.A (v - m) (by omega) _ hp
    rw [fB_ar B (by omega) c']
    set d := D (v-m) (u%2) with hd
    have w : up m u d < m := by unfold up; split_ifs <;> omega
    have p2 : up m u d % 2 = (u % 2 + d) % 2 := by unfold up; split_ifs <;> omega
    refine ⟨by omega, .inr (.inr ⟨by omega, w⟩), ?_, ?_⟩
    · unfold up; split_ifs <;> omega
    · rw [fB_ra B w (by omega), p2, show v = m + (v - m) by omega, a4, if_pos (by omega)]
      unfold up; split_ifs <;> omega

/-- One cycle at a ring vertex. -/
lemma cyc_ring {v : ℕ} (hv : v < m) (g : Perm (Fin (m+5))) (hg : ∀ u, (g u).val = fB m ph D v u.val) :
    g.IsCycle := by
  have big := B.big
  have hp : v % 2 < 2 := Nat.mod_lt _ (by omega)
  -- the vertex at the dart `x`
  let dc : ℕ → ℕ := fun x => if x < m then up m v x else x
  have dl : ∀ x, dom m x → dc x < m + 5 := by
    intro x hx; simp only [dc]; unfold up dom at *; split_ifs <;> omega
  have hn : 0 < m + 5 := by omega
  let pt : ℕ → Fin (m+5) := fun x => ⟨dc x % (m+5), Nat.mod_lt _ hn⟩
  have ptv : ∀ x, dom m x → (pt x).val = dc x := fun x hx => Nat.mod_eq_of_lt (dl x hx)
  have key : ∀ x, dom m x → g (pt x) = pt (ph (v%2) x) := by
    intro x hx
    have f1 := (B.F _ hp _ hx).1
    apply Fin.ext
    rw [hg, ptv x hx, ptv _ f1]
    simp only [dc]
    by_cases c : x < m
    · have w : up m v x < m := by unfold up; split_ifs <;> omega
      have : df m v (up m v x) = x := by unfold df up; split_ifs <;> omega
      rw [if_pos c, fB_ring B hv w, this]
    · rw [if_neg c, fB_ra B hv (by omega)]
  have all := B.C _ hp (fun x y => g.SameCycle (pt x) (pt y))
    ⟨fun _ => Perm.SameCycle.refl _ _, fun h => h.symm, fun h1 h2 => h1.trans h2⟩
    (fun x hx => by
      show g.SameCycle (pt x) (pt (ph (v%2) x))
      rw [← key x hx]; exact Perm.sameCycle_apply_right.2 (Perm.SameCycle.refl _ _))
  have d2 : dom m 2 := .inl (by omega)
  refine ⟨pt 2, ?_, ?_⟩
  · rw [key 2 d2]
    intro E
    have f := B.F _ hp _ d2
    have E' := congrArg Fin.val E
    rw [ptv _ f.1, ptv _ d2] at E'
    have f1 := f.1
    have f2 := f.2.1
    simp only [dc] at E'
    unfold up dom at *; split_ifs at * <;> omega
  · intro u hu
    have hG : GB m v u.val := by
      by_contra c; apply hu; apply Fin.ext; rw [hg]; exact fB_id B (by omega) u.isLt c
    have : ∃ x, dom m x ∧ pt x = u := by
      by_cases c : u.val < m
      · refine ⟨df m v u, (GB_df big hv c).1 hG, ?_⟩
        apply Fin.ext; rw [ptv _ ((GB_df big hv c).1 hG)]
        simp only [dc]; unfold up df; split_ifs <;> omega
      · have : dom m u.val := .inr (by omega)
        refine ⟨u.val, this, ?_⟩
        apply Fin.ext; rw [ptv _ this]; simp only [dc, if_neg c]
    obtain ⟨x, hx, rfl⟩ := this
    exact all _ _ d2 hx

/-- One cycle at an apex. -/
lemma cyc_apex {v : ℕ} (hv : m ≤ v) (hv' : v < m + 5) (g : Perm (Fin (m+5)))
    (hg : ∀ u, (g u).val = fB m ph D v u.val) : g.IsCycle := by
  have big := B.big; have ev := B.ev
  have hj : v - m < 5 := by omega
  obtain ⟨a1, a2, a3, _⟩ := B.A _ hj 0 (by omega)
  obtain ⟨b1, b2, b3, _⟩ := B.A _ hj 1 (by omega)
  have hS := B.S _ hj
  set d0 := D (v-m) 0
  set d1 := D (v-m) 1
  have hn : 0 < m := by omega
  let pt : ℕ → Fin (m+5) := fun x => ⟨x % m, by have := Nat.mod_lt x hn; omega⟩
  have st : ∀ x, x % 2 = 0 → g (pt x) = pt (x + d0) := by
    intro x hx
    apply Fin.ext
    have hl := Nat.mod_lt x hn
    have e : (x % m) % 2 = 0 := by rw [Nat.mod_mod_of_dvd _ (Nat.dvd_of_mod_eq_zero ev)]; exact hx
    rw [hg]
    show fB m ph D v (x % m) = (x + d0) % m
    rw [fB_ar B hv hl, e, Nat.add_mod x d0 m, Nat.mod_eq_of_lt (show d0 < m by omega)]
    show up m (x%m) d0 = _
    exact arith2 m _ d0 hl (by omega)
  have st' : ∀ x, x % 2 = 1 → g (pt x) = pt (x + d1) := by
    intro x hx
    apply Fin.ext
    have hl := Nat.mod_lt x hn
    have e : (x % m) % 2 = 1 := by rw [Nat.mod_mod_of_dvd _ (Nat.dvd_of_mod_eq_zero ev)]; exact hx
    rw [hg]
    show fB m ph D v (x % m) = (x + d1) % m
    rw [fB_ar B hv hl, e, Nat.add_mod x d1 m, Nat.mod_eq_of_lt (show d1 < m by omega)]
    show up m (x%m) d1 = _
    exact arith2 m _ d1 hl (by omega)
  have two : ∀ k, g.SameCycle (pt 0) (pt (k * (d0 + d1))) := by
    intro k
    induction k with
    | zero => rw [Nat.zero_mul]
    | succ k ih =>
      have e : (k * (d0+d1)) % 2 = 0 := by rw [Nat.mul_mod, show (d0+d1)%2 = 0 by omega, Nat.mul_zero]
      have := Perm.sameCycle_apply_right.2 (Perm.sameCycle_apply_right.2 ih)
      rw [st _ e, st' _ (by omega)] at this
      rwa [show k * (d0+d1) + d0 + d1 = (k+1) * (d0+d1) by ring] at this
  -- a multiple of the sum is 2
  obtain ⟨k0, _, hk0⟩ := Nat.exists_mul_mod_eq_one_of_coprime (n := (d0+d1)/2) (k := m/2) (by
      have h1 : Nat.gcd ((d0+d1)/2) (m/2) = 1 := by
        have := Nat.gcd_div (m := d0+d1) (n := m) (k := 2) (by omega) (by omega)
        rw [this, hS]
      exact h1) (by omega)
  have k2 : (k0 * (d0+d1)) % m = 2 := by
    have e1 : k0 * (d0+d1) = 2 * ((d0+d1)/2 * k0) := by
      have : d0 + d1 = 2 * ((d0+d1)/2) := by omega
      calc k0 * (d0+d1) = k0 * (2 * ((d0+d1)/2)) := by rw [← this]
        _ = _ := by ring
    have e2 : m = 2 * (m/2) := by omega
    rw [e1, e2, Nat.mul_mod_mul_left, hk0]
  have evs : ∀ t, g.SameCycle (pt 0) (pt (2*t)) := by
    intro t
    have := two (t * k0)
    have e : pt (t * k0 * (d0+d1)) = pt (2*t) := by
      apply Fin.ext
      show t * k0 * (d0+d1) % m = 2*t % m
      rw [mul_assoc, Nat.mul_mod, k2, Nat.mul_comm 2 t, Nat.mul_mod t 2 m, Nat.mod_eq_of_lt (show 2 < m by omega)]
    rwa [e] at this
  have lt0 : ∀ x, x < m → (pt x).val = x := fun x hx => Nat.mod_eq_of_lt hx
  refine ⟨pt 0, ?_, ?_⟩
  · rw [st 0 rfl]
    intro E
    have := congrArg Fin.val E
    rw [lt0 _ (by omega), lt0 _ (by omega)] at this
    omega
  · intro u hu
    have c : u.val < m := by
      by_contra c; apply hu; apply Fin.ext; rw [hg]; exact fB_aa B hv (by omega)
    rcases Nat.mod_two_eq_zero_or_one u.val with e | e
    · have := evs (u.val/2)
      rwa [show 2 * (u.val/2) = u.val by omega, show pt u.val = u from Fin.ext (lt0 _ c)] at this
    · -- step once more from the odd vertex
      have h1 := evs ((u.val + d1)/2)
      rw [show 2 * ((u.val+d1)/2) = u.val + d1 by omega, ← st' _ e, show pt u.val = u from Fin.ext (lt0 _ c)] at h1
      exact Perm.sameCycle_apply_right.1 h1
end
end CycSeven
end

section
open Equiv
namespace CycSeven.A

def ph0 (q x : ℕ) : ℕ :=
  if x < 12*q+4 then
   if x < 12*q then
    if x < 3 then
     if x = 2 then 12*q-6 else
     x
    else
     if 6*q+7 ≤ x ∧ x ≤ 12*q-1 ∧ (x-(6*q+7))%2 = 0 then 12 + 4*((x-(6*q+7))/2) else
     if x < 12*q-5 then
      if 10 ≤ x ∧ x ≤ 12*q-6 ∧ (x-(10))%4 = 0 then 6*q+5 + 2*((x-(10))/4) else
      if 4 ≤ x ∧ x ≤ 12*q-12 ∧ (x-(4))%4 = 0 then 18*q+1 + 2*((x-(4))/4) else
      if x < 6*q then
       if 3 ≤ x ∧ x ≤ 6*q-5 ∧ ((6*q-5)-x)%2 = 0 then 24*q-8 - 4*(((6*q-5)-x)/2) else
       if x = 6 then 12*q+2 else
       if x = 6*q-1 then 12*q-1 else
       if x = 6*q-3 then 24*q+6 else
       x
      else
       if x = 6*q+5 then 8 else
       if x = 12*q-8 then 24*q else
       if x = 6*q+1 then 24*q+2 else
       if x = 6*q+3 then 24*q+4 else
       x
     else
      if x = 12*q-2 then 24*q-1 else
      if x = 12*q-4 then 24*q-4 else
      x
   else
    if x = 12*q+1 then 12*q+4 else
    if x = 12*q then 12*q+6 else
    if x = 12*q+2 then 4 else
    if x = 12*q+3 then 24*q+3 else
    x
  else
   if x < 24*q-3 then
    if x < 12*q+5 then
     if x = 12*q+4 then 12*q else
     x
    else
     if 12*q+6 ≤ x ∧ x ≤ 24*q-10 ∧ ((24*q-10)-x)%4 = 0 then 6*q-5 - 2*(((24*q-10)-x)/4) else
     if 12*q+5 ≤ x ∧ x ≤ 18*q-3 ∧ ((18*q-3)-x)%2 = 0 then 24*q-2 - 4*(((18*q-3)-x)/2) else
     if 12*q+12 ≤ x ∧ x ≤ 24*q-4 ∧ ((24*q-4)-x)%4 = 0 then 18*q-3 - 2*(((24*q-4)-x)/4) else
     if 18*q+3 ≤ x ∧ x ≤ 24*q-5 ∧ (x-(18*q+3))%2 = 0 then 6 + 4*((x-(18*q+3))/2) else
     if x = 24*q-6 then 6*q-3 else
     if x = 12*q+8 then 12*q+10 else
     if x = 18*q-1 then 12*q+1 else
     if x = 18*q+1 then 24*q+5 else
     x
   else
    if x < 24*q+1 then
     if x = 24*q-3 then 2 else
     if x = 24*q then 24*q-5 else
     if x = 24*q-2 then 12*q-2 else
     if x = 24*q-1 then 24*q-3 else
     x
    else
     if x = 24*q+2 then 18*q-1 else
     if x = 24*q+3 then 6*q+1 else
     if x = 24*q+4 then 12*q+3 else
     if x = 24*q+5 then 6*q+3 else
     if x = 24*q+6 then 6*q-1 else
     x

def ph1 (q x : ℕ) : ℕ :=
  if x < 12*q+2 then
   if x < 6*q+2 then
    if x < 6 then
     if x = 4 then 14*q+2 else
     if x = 3 then 12*q+1 else
     if x = 2 then 16*q+2 else
     if x = 5 then 2 else
     x
    else
     if 9 ≤ x ∧ x ≤ 6*q+1 ∧ ((6*q+1)-x)%2 = 0 then 6*q+5 + 2*(((6*q+1)-x)/2) else
     if x < 4*q-1 then
      if 6 ≤ x ∧ x ≤ 4*q-6 ∧ (x-(6))%4 = 0 then 6*q+4 + 2*((x-(6))/4) else
      if 8 ≤ x ∧ x ≤ 4*q-4 ∧ (x-(8))%4 = 0 then 10*q+6 + 2*((x-(8))/4) else
      if x = 7 then 5 else
      if x = 4*q-2 then 10*q else
      x
     else
      if 4*q+4 ≤ x ∧ x ≤ 6*q-2 ∧ ((6*q-2)-x)%2 = 0 then 24*q-4 - 4*(((6*q-2)-x)/2) else
      if x = 6*q then 18*q+3 else
      if x = 4*q+2 then 4 else
      if x = 4*q then 12*q+2 else
      x
   else
    if x < 12*q-1 then
     if x < 6*q+4 then
      if x = 6*q+2 then 20*q+4 else
      if x = 6*q+3 then 24*q+2 else
      x
     else
      if 6*q+5 ≤ x ∧ x ≤ 12*q-3 ∧ (x-(6*q+5))%2 = 0 then 6*q-1 - 2*((x-(6*q+5))/2) else
      if x < 8*q+3 then
       if 6*q+4 ≤ x ∧ x ≤ 8*q-2 ∧ (x-(6*q+4))%2 = 0 then 8 + 4*((x-(6*q+4))/2) else
       if x = 8*q then 8*q+2 else
       if x = 8*q+2 then 20*q+2 else
       x
      else
       if 10*q+4 ≤ x ∧ x ≤ 12*q-2 ∧ (x-(10*q+4))%2 = 0 then 10*q-2 - 2*((x-(10*q+4))/2) else
       if 8*q+4 ≤ x ∧ x ≤ 10*q-2 ∧ ((10*q-2)-x)%2 = 0 then 24*q-6 - 4*(((10*q-2)-x)/2) else
       if x = 10*q then 10*q+4 else
       if x = 10*q+2 then 4*q else
       x
    else
     if x = 12*q+1 then 6*q-2 else
     if x = 12*q then 16*q else
     if x = 12*q-1 then 24*q+4 else
     x
  else
   if x < 18*q+4 then
    if x < 18*q-1 then
     if 12*q+5 ≤ x ∧ x ≤ 18*q-3 ∧ ((18*q-3)-x)%2 = 0 then 18*q+7 + 2*(((18*q-3)-x)/2) else
     if x < 14*q+1 then
      if 12*q+2 ≤ x ∧ x ≤ 14*q-4 ∧ ((14*q-4)-x)%2 = 0 then 14*q+4 + 2*(((14*q-4)-x)/2) else
      if x = 14*q-2 then 24*q-2 else
      if x = 12*q+3 then 18*q+2 else
      if x = 14*q then 8*q else
      x
     else
      if 16*q+4 ≤ x ∧ x ≤ 18*q-2 ∧ ((18*q-2)-x)%2 = 0 then 18*q+4 + 2*(((18*q-2)-x)/2) else
      if 14*q+4 ≤ x ∧ x ≤ 16*q-2 ∧ (x-(14*q+4))%2 = 0 then 6 + 4*((x-(14*q+4))/2) else
      if x = 16*q then 24*q else
      if x = 14*q+2 then 18*q else
      if x = 16*q+2 then 6*q else
      x
    else
     if x = 18*q then 14*q else
     if x = 18*q+2 then 10*q+2 else
     if x = 18*q+1 then 24*q+3 else
     if x = 18*q-1 then 24*q+5 else
     if x = 18*q+3 then 24*q+6 else
     x
   else
    if x < 24*q then
     if x < 18*q+6 then
      if x = 18*q+5 then 18*q-3 else
      if x = 18*q+4 then 6*q+3 else
      x
     else
      if 20*q+6 ≤ x ∧ x ≤ 24*q-6 ∧ ((24*q-6)-x)%4 = 0 then 6*q-4 - 2*(((24*q-6)-x)/4) else
      if 18*q+6 ≤ x ∧ x ≤ 20*q ∧ (x-(18*q+6))%2 = 0 then 18*q-2 - 2*((x-(18*q+6))/2) else
      if 20*q+8 ≤ x ∧ x ≤ 24*q-4 ∧ ((24*q-4)-x)%4 = 0 then 14*q-2 - 2*(((24*q-4)-x)/4) else
      if 18*q+7 ≤ x ∧ x ≤ 24*q-1 ∧ (x-(18*q+7))%2 = 0 then 18*q-5 - 2*((x-(18*q+7))/2) else
      if x = 20*q+4 then 20*q else
      if x = 24*q-2 then 4*q-2 else
      if x = 20*q+2 then 6*q+2 else
      x
    else
     if x = 24*q then 3 else
     if x = 24*q+2 then 18*q+1 else
     if x = 24*q+3 then 12*q-1 else
     if x = 24*q+4 then 18*q-1 else
     if x = 24*q+5 then 6*q+1 else
     if x = 24*q+6 then 18*q+5 else
     x

def ph (q p x : ℕ) : ℕ := if p = 0 then ph0 q x else ph1 q x

lemma phz (q x : ℕ) : ph q 0 x = ph0 q x := rfl
lemma pho (q x : ℕ) : ph q 1 x = ph1 q x := rfl

def D (q j p : ℕ) : ℕ :=
  if j = 0 then (if p = 0 then 6*q+1 else 6*q+3)
  else if j = 1 then (if p = 0 then 12*q+3 else 18*q+1)
  else if j = 2 then (if p = 0 then 6*q+3 else 12*q-1)
  else if j = 3 then (if p = 0 then 18*q+1 else 18*q-1)
  else if j = 4 then (if p = 0 then 6*q-3 else 18*q+3)
  else 0

lemma z0 (q : ℕ) (hq : 3 ≤ q) (x : ℕ) (hx : ¬ dom (24*q+2) x) : ph0 q x = x := by
  unfold dom at hx
  unfold ph0
  by_cases h : x < 12*q+4
  · refine (if_pos h).trans ?_
    by_cases h : x < 12*q
    · refine (if_pos h).trans ?_
      by_cases h : x < 3
      · refine (if_pos h).trans ?_
        iterate 1 refine (if_neg (by omega)).trans ?_
        rfl
      · refine (if_neg h).trans ?_
        iterate 1 refine (if_neg (by omega)).trans ?_
        by_cases h : x < 12*q-5
        · refine (if_pos h).trans ?_
          iterate 2 refine (if_neg (by omega)).trans ?_
          by_cases h : x < 6*q
          · refine (if_pos h).trans ?_
            iterate 4 refine (if_neg (by omega)).trans ?_
            rfl
          · refine (if_neg h).trans ?_
            iterate 4 refine (if_neg (by omega)).trans ?_
            rfl
        · refine (if_neg h).trans ?_
          iterate 2 refine (if_neg (by omega)).trans ?_
          rfl
    · refine (if_neg h).trans ?_
      iterate 4 refine (if_neg (by omega)).trans ?_
      rfl
  · refine (if_neg h).trans ?_
    by_cases h : x < 24*q-3
    · refine (if_pos h).trans ?_
      by_cases h : x < 12*q+5
      · refine (if_pos h).trans ?_
        iterate 1 refine (if_neg (by omega)).trans ?_
        rfl
      · refine (if_neg h).trans ?_
        iterate 8 refine (if_neg (by omega)).trans ?_
        rfl
    · refine (if_neg h).trans ?_
      by_cases h : x < 24*q+1
      · refine (if_pos h).trans ?_
        iterate 4 refine (if_neg (by omega)).trans ?_
        rfl
      · refine (if_neg h).trans ?_
        iterate 5 refine (if_neg (by omega)).trans ?_
        rfl

lemma z1 (q : ℕ) (hq : 3 ≤ q) (x : ℕ) (hx : ¬ dom (24*q+2) x) : ph1 q x = x := by
  unfold dom at hx
  unfold ph1
  by_cases h : x < 12*q+2
  · refine (if_pos h).trans ?_
    by_cases h : x < 6*q+2
    · refine (if_pos h).trans ?_
      by_cases h : x < 6
      · refine (if_pos h).trans ?_
        iterate 4 refine (if_neg (by omega)).trans ?_
        rfl
      · refine (if_neg h).trans ?_
        iterate 1 refine (if_neg (by omega)).trans ?_
        by_cases h : x < 4*q-1
        · refine (if_pos h).trans ?_
          iterate 4 refine (if_neg (by omega)).trans ?_
          rfl
        · refine (if_neg h).trans ?_
          iterate 4 refine (if_neg (by omega)).trans ?_
          rfl
    · refine (if_neg h).trans ?_
      by_cases h : x < 12*q-1
      · refine (if_pos h).trans ?_
        by_cases h : x < 6*q+4
        · refine (if_pos h).trans ?_
          iterate 2 refine (if_neg (by omega)).trans ?_
          rfl
        · refine (if_neg h).trans ?_
          iterate 1 refine (if_neg (by omega)).trans ?_
          by_cases h : x < 8*q+3
          · refine (if_pos h).trans ?_
            iterate 3 refine (if_neg (by omega)).trans ?_
            rfl
          · refine (if_neg h).trans ?_
            iterate 4 refine (if_neg (by omega)).trans ?_
            rfl
      · refine (if_neg h).trans ?_
        iterate 3 refine (if_neg (by omega)).trans ?_
        rfl
  · refine (if_neg h).trans ?_
    by_cases h : x < 18*q+4
    · refine (if_pos h).trans ?_
      by_cases h : x < 18*q-1
      · refine (if_pos h).trans ?_
        iterate 1 refine (if_neg (by omega)).trans ?_
        by_cases h : x < 14*q+1
        · refine (if_pos h).trans ?_
          iterate 4 refine (if_neg (by omega)).trans ?_
          rfl
        · refine (if_neg h).trans ?_
          iterate 5 refine (if_neg (by omega)).trans ?_
          rfl
      · refine (if_neg h).trans ?_
        iterate 5 refine (if_neg (by omega)).trans ?_
        rfl
    · refine (if_neg h).trans ?_
      by_cases h : x < 24*q
      · refine (if_pos h).trans ?_
        by_cases h : x < 18*q+6
        · refine (if_pos h).trans ?_
          iterate 2 refine (if_neg (by omega)).trans ?_
          rfl
        · refine (if_neg h).trans ?_
          iterate 7 refine (if_neg (by omega)).trans ?_
          rfl
      · refine (if_neg h).trans ?_
        iterate 6 refine (if_neg (by omega)).trans ?_
        rfl

lemma l0 (q : ℕ) (hq : 3 ≤ q) (j : ℕ) (hj : j < q-2) :
    ph q 1 (6 + 4*j) = 6*q+4 + 2*j ∧ ph q 1 (6*q-2 - 2*j) = 24*q-4 - 4*j ∧ ph q 1 (18*q-2 - 2*j) = 18*q+4 + 2*j := by
  refine ⟨?_, ?_, ?_⟩
  · rw [pho]
    unfold ph1
    iterate 2 refine (if_pos (by omega)).trans ?_
    iterate 2 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    exact (if_pos (by omega)).trans (by omega)
  · rw [pho]
    unfold ph1
    iterate 2 refine (if_pos (by omega)).trans ?_
    iterate 3 refine (if_neg (by omega)).trans ?_
    exact (if_pos (by omega)).trans (by omega)
  · rw [pho]
    unfold ph1
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 2 refine (if_pos (by omega)).trans ?_
    iterate 2 refine (if_neg (by omega)).trans ?_
    exact (if_pos (by omega)).trans (by omega)

lemma l1 (q : ℕ) (hq : 3 ≤ q) (j : ℕ) (hj : j < q-2) :
    ph q 1 (24*q-6 - 4*j) = 6*q-4 - 2*j ∧ ph q 1 (6*q+4 + 2*j) = 8 + 4*j ∧ ph q 1 (18*q+6 + 2*j) = 18*q-2 - 2*j := by
  refine ⟨?_, ?_, ?_⟩
  · rw [pho]
    unfold ph1
    iterate 2 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    exact (if_pos (by omega)).trans (by omega)
  · rw [pho]
    unfold ph1
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 2 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    exact (if_pos (by omega)).trans (by omega)
  · rw [pho]
    unfold ph1
    iterate 2 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 2 refine (if_neg (by omega)).trans ?_
    exact (if_pos (by omega)).trans (by omega)

lemma l2 (q : ℕ) (hq : 3 ≤ q) (j : ℕ) (hj : j < q-2) :
    ph q 1 (10*q+4 + 2*j) = 10*q-2 - 2*j ∧ ph q 1 (24*q-4 - 4*j) = 14*q-2 - 2*j ∧ ph q 1 (14*q+4 + 2*j) = 6 + 4*j := by
  refine ⟨?_, ?_, ?_⟩
  · rw [pho]
    unfold ph1
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 3 refine (if_neg (by omega)).trans ?_
    exact (if_pos (by omega)).trans (by omega)
  · rw [pho]
    unfold ph1
    iterate 2 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 3 refine (if_neg (by omega)).trans ?_
    exact (if_pos (by omega)).trans (by omega)
  · rw [pho]
    unfold ph1
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 2 refine (if_pos (by omega)).trans ?_
    iterate 3 refine (if_neg (by omega)).trans ?_
    exact (if_pos (by omega)).trans (by omega)

lemma l3 (q : ℕ) (hq : 3 ≤ q) (j : ℕ) (hj : j < q-2) :
    ph q 1 (8 + 4*j) = 10*q+6 + 2*j ∧ ph q 1 (10*q-2 - 2*j) = 24*q-6 - 4*j ∧ ph q 1 (14*q-4 - 2*j) = 14*q+4 + 2*j := by
  refine ⟨?_, ?_, ?_⟩
  · rw [pho]
    unfold ph1
    iterate 2 refine (if_pos (by omega)).trans ?_
    iterate 2 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    exact (if_pos (by omega)).trans (by omega)
  · rw [pho]
    unfold ph1
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 4 refine (if_neg (by omega)).trans ?_
    exact (if_pos (by omega)).trans (by omega)
  · rw [pho]
    unfold ph1
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 2 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    exact (if_pos (by omega)).trans (by omega)

lemma l4 (q : ℕ) (hq : 3 ≤ q) (j : ℕ) (hj : j < 3*q-3) :
    ph q 0 (10 + 4*j) = 6*q+5 + 2*j ∧ ph q 0 (6*q-5 - 2*j) = 24*q-8 - 4*j ∧ ph q 1 (18*q-3 - 2*j) = 18*q+7 + 2*j := by
  refine ⟨?_, ?_, ?_⟩
  · rw [phz]
    unfold ph0
    iterate 2 refine (if_pos (by omega)).trans ?_
    iterate 2 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    exact (if_pos (by omega)).trans (by omega)
  · rw [phz]
    unfold ph0
    iterate 2 refine (if_pos (by omega)).trans ?_
    iterate 2 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 2 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    exact (if_pos (by omega)).trans (by omega)
  · rw [pho]
    unfold ph1
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 2 refine (if_pos (by omega)).trans ?_
    exact (if_pos (by omega)).trans (by omega)

lemma l5 (q : ℕ) (hq : 3 ≤ q) (j : ℕ) (hj : j < 3*q-3) :
    ph q 0 (24*q-10 - 4*j) = 6*q-5 - 2*j ∧ ph q 0 (6*q+7 + 2*j) = 12 + 4*j ∧ ph q 1 (18*q+7 + 2*j) = 18*q-5 - 2*j := by
  refine ⟨?_, ?_, ?_⟩
  · rw [phz]
    unfold ph0
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    exact (if_pos (by omega)).trans (by omega)
  · rw [phz]
    unfold ph0
    iterate 2 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    exact (if_pos (by omega)).trans (by omega)
  · rw [pho]
    unfold ph1
    iterate 2 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 4 refine (if_neg (by omega)).trans ?_
    exact (if_pos (by omega)).trans (by omega)

lemma l6 (q : ℕ) (hq : 3 ≤ q) (j : ℕ) (hj : j < 3*q-3) :
    ph q 0 (4 + 4*j) = 18*q+1 + 2*j ∧ ph q 0 (18*q-3 - 2*j) = 24*q-2 - 4*j ∧ ph q 1 (6*q+1 - 2*j) = 6*q+5 + 2*j := by
  refine ⟨?_, ?_, ?_⟩
  · rw [phz]
    unfold ph0
    iterate 2 refine (if_pos (by omega)).trans ?_
    iterate 2 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    exact (if_pos (by omega)).trans (by omega)
  · rw [phz]
    unfold ph0
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 2 refine (if_neg (by omega)).trans ?_
    exact (if_pos (by omega)).trans (by omega)
  · rw [pho]
    unfold ph1
    iterate 2 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    exact (if_pos (by omega)).trans (by omega)

lemma l7 (q : ℕ) (hq : 3 ≤ q) (j : ℕ) (hj : j < 3*q-3) :
    ph q 0 (24*q-4 - 4*j) = 18*q-3 - 2*j ∧ ph q 0 (18*q+3 + 2*j) = 6 + 4*j ∧ ph q 1 (6*q+5 + 2*j) = 6*q-1 - 2*j := by
  refine ⟨?_, ?_, ?_⟩
  · rw [phz]
    unfold ph0
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 3 refine (if_neg (by omega)).trans ?_
    exact (if_pos (by omega)).trans (by omega)
  · rw [phz]
    unfold ph0
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 4 refine (if_neg (by omega)).trans ?_
    exact (if_pos (by omega)).trans (by omega)
  · rw [pho]
    unfold ph1
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    exact (if_pos (by omega)).trans (by omega)

lemma l8 (q : ℕ) (hq : 3 ≤ q) :
    ph q 1 (4) = 14*q+2 ∧ ph q 1 (14*q-2) = 24*q-2 ∧ ph q 1 (10*q) = 10*q+4 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [pho]
    unfold ph1
    iterate 3 refine (if_pos (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [pho]
    unfold ph1
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 2 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [pho]
    unfold ph1
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 5 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

lemma l9 (q : ℕ) (hq : 3 ≤ q) :
    ph q 0 (6*q+5) = 8 ∧ ph q 1 (18*q+5) = 18*q-3 ∧ ph q 0 (24*q-6) = 6*q-3 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [phz]
    unfold ph0
    iterate 2 refine (if_pos (by omega)).trans ?_
    iterate 2 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 3 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [pho]
    unfold ph1
    iterate 2 refine (if_neg (by omega)).trans ?_
    iterate 2 refine (if_pos (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phz]
    unfold ph0
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 5 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

lemma l10 (q : ℕ) (hq : 3 ≤ q) :
    ph q 0 (2) = 12*q-6 ∧ ph q 0 (12*q-8) = 24*q ∧ ph q 0 (12*q+8) = 12*q+10 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [phz]
    unfold ph0
    iterate 3 refine (if_pos (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phz]
    unfold ph0
    iterate 2 refine (if_pos (by omega)).trans ?_
    iterate 2 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 4 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phz]
    unfold ph0
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 6 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

lemma l11 (q : ℕ) (hq : 3 ≤ q) :
    ph q 0 (12*q-2) = 24*q-1 ∧ ph q 0 (12*q+1) = 12*q+4 ∧ ph q 1 (3) = 12*q+1 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [phz]
    unfold ph0
    iterate 2 refine (if_pos (by omega)).trans ?_
    iterate 3 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phz]
    unfold ph0
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [pho]
    unfold ph1
    iterate 3 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

lemma l12 (q : ℕ) (hq : 3 ≤ q) :
    ph q 0 (6) = 12*q+2 ∧ ph q 0 (12*q-4) = 24*q-4 ∧ ph q 0 (12*q) = 12*q+6 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [phz]
    unfold ph0
    iterate 2 refine (if_pos (by omega)).trans ?_
    iterate 2 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 2 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phz]
    unfold ph0
    iterate 2 refine (if_pos (by omega)).trans ?_
    iterate 4 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phz]
    unfold ph0
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 2 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

lemma l13 (q : ℕ) (hq : 3 ≤ q) :
    ph q 0 (24*q-3) = 2 ∧ ph q 1 (7) = 5 ∧ ph q 0 (24*q) = 24*q-5 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [phz]
    unfold ph0
    iterate 2 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [pho]
    unfold ph1
    iterate 2 refine (if_pos (by omega)).trans ?_
    iterate 2 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 2 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phz]
    unfold ph0
    iterate 2 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

lemma l14 (q : ℕ) (hq : 3 ≤ q) :
    ph q 0 (24*q-2) = 12*q-2 ∧ ph q 0 (12*q+2) = 4 ∧ ph q 0 (12*q+4) = 12*q := by
  refine ⟨?_, ?_, ?_⟩
  · rw [phz]
    unfold ph0
    iterate 2 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 2 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phz]
    unfold ph0
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 3 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phz]
    unfold ph0
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 2 refine (if_pos (by omega)).trans ?_
    exact if_pos (by omega)

lemma l15 (q : ℕ) (hq : 3 ≤ q) :
    ph q 0 (6*q-1) = 12*q-1 ∧ ph q 1 (6*q) = 18*q+3 ∧ ph q 1 (12*q+3) = 18*q+2 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [phz]
    unfold ph0
    iterate 2 refine (if_pos (by omega)).trans ?_
    iterate 2 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 2 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 2 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [pho]
    unfold ph1
    iterate 2 refine (if_pos (by omega)).trans ?_
    iterate 4 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [pho]
    unfold ph1
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 2 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 2 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

lemma l16 (q : ℕ) (hq : 3 ≤ q) :
    ph q 0 (18*q-1) = 12*q+1 ∧ ph q 1 (18*q+4) = 6*q+3 ∧ ph q 1 (12*q+1) = 6*q-2 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [phz]
    unfold ph0
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 7 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [pho]
    unfold ph1
    iterate 2 refine (if_neg (by omega)).trans ?_
    iterate 2 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [pho]
    unfold ph1
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 2 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

lemma l17 (q : ℕ) (hq : 3 ≤ q) :
    ph q 1 (4*q+2) = 4 ∧ ph q 1 (20*q+4) = 20*q ∧ ph q 1 (24*q-2) = 4*q-2 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [pho]
    unfold ph1
    iterate 2 refine (if_pos (by omega)).trans ?_
    iterate 5 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [pho]
    unfold ph1
    iterate 2 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 5 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [pho]
    unfold ph1
    iterate 2 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 6 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

lemma l18 (q : ℕ) (hq : 3 ≤ q) :
    ph q 1 (8*q) = 8*q+2 ∧ ph q 1 (2) = 16*q+2 ∧ ph q 1 (16*q) = 24*q := by
  refine ⟨?_, ?_, ?_⟩
  · rw [pho]
    unfold ph1
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 2 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [pho]
    unfold ph1
    iterate 3 refine (if_pos (by omega)).trans ?_
    iterate 2 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [pho]
    unfold ph1
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 2 refine (if_pos (by omega)).trans ?_
    iterate 4 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

lemma l19 (q : ℕ) (hq : 3 ≤ q) :
    ph q 1 (14*q+2) = 18*q ∧ ph q 1 (4*q-2) = 10*q ∧ ph q 1 (6*q+2) = 20*q+4 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [pho]
    unfold ph1
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 2 refine (if_pos (by omega)).trans ?_
    iterate 5 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [pho]
    unfold ph1
    iterate 2 refine (if_pos (by omega)).trans ?_
    iterate 2 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 3 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [pho]
    unfold ph1
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 2 refine (if_pos (by omega)).trans ?_
    exact if_pos (by omega)

lemma l20 (q : ℕ) (hq : 3 ≤ q) :
    ph q 1 (12*q) = 16*q ∧ ph q 1 (4*q) = 12*q+2 ∧ ph q 1 (8*q+2) = 20*q+2 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [pho]
    unfold ph1
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 3 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [pho]
    unfold ph1
    iterate 2 refine (if_pos (by omega)).trans ?_
    iterate 6 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [pho]
    unfold ph1
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 2 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 2 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

lemma l21 (q : ℕ) (hq : 3 ≤ q) :
    ph q 0 (24*q-1) = 24*q-3 ∧ ph q 1 (24*q) = 3 ∧ ph q 1 (5) = 2 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [phz]
    unfold ph0
    iterate 2 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 3 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [pho]
    unfold ph1
    iterate 3 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [pho]
    unfold ph1
    iterate 3 refine (if_pos (by omega)).trans ?_
    iterate 3 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

lemma l22 (q : ℕ) (hq : 3 ≤ q) :
    ph q 1 (20*q+2) = 6*q+2 ∧ ph q 1 (10*q+2) = 4*q ∧ ph q 1 (18*q) = 14*q := by
  refine ⟨?_, ?_, ?_⟩
  · rw [pho]
    unfold ph1
    iterate 2 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 7 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [pho]
    unfold ph1
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 6 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [pho]
    unfold ph1
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

lemma l23 (q : ℕ) (hq : 3 ≤ q) :
    ph q 1 (16*q+2) = 6*q ∧ ph q 1 (14*q) = 8*q ∧ ph q 1 (18*q+2) = 10*q+2 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [pho]
    unfold ph1
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 2 refine (if_pos (by omega)).trans ?_
    iterate 6 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [pho]
    unfold ph1
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 2 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 3 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [pho]
    unfold ph1
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 2 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

lemma l24 (q : ℕ) (hq : 3 ≤ q) :
    ph q 0 (6*q+1) = 24*q+2 ∧ ph q 1 (24*q+2) = 18*q+1 := by
  refine ⟨?_, ?_⟩
  · rw [phz]
    unfold ph0
    iterate 2 refine (if_pos (by omega)).trans ?_
    iterate 2 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 5 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [pho]
    unfold ph1
    iterate 4 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

lemma l25 (q : ℕ) (hq : 3 ≤ q) :
    ph q 1 (6*q+3) = 24*q+2 ∧ ph q 0 (24*q+2) = 18*q-1 := by
  refine ⟨?_, ?_⟩
  · rw [pho]
    unfold ph1
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 2 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phz]
    unfold ph0
    iterate 3 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

lemma l26 (q : ℕ) (hq : 3 ≤ q) :
    ph q 0 (12*q+3) = 24*q+3 ∧ ph q 1 (24*q+3) = 12*q-1 := by
  refine ⟨?_, ?_⟩
  · rw [phz]
    unfold ph0
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 4 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [pho]
    unfold ph1
    iterate 5 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

lemma l27 (q : ℕ) (hq : 3 ≤ q) :
    ph q 1 (18*q+1) = 24*q+3 ∧ ph q 0 (24*q+3) = 6*q+1 := by
  refine ⟨?_, ?_⟩
  · rw [pho]
    unfold ph1
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 3 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phz]
    unfold ph0
    iterate 4 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

lemma l28 (q : ℕ) (hq : 3 ≤ q) :
    ph q 0 (6*q+3) = 24*q+4 ∧ ph q 1 (24*q+4) = 18*q-1 := by
  refine ⟨?_, ?_⟩
  · rw [phz]
    unfold ph0
    iterate 2 refine (if_pos (by omega)).trans ?_
    iterate 2 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 6 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [pho]
    unfold ph1
    iterate 6 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

lemma l29 (q : ℕ) (hq : 3 ≤ q) :
    ph q 1 (12*q-1) = 24*q+4 ∧ ph q 0 (24*q+4) = 12*q+3 := by
  refine ⟨?_, ?_⟩
  · rw [pho]
    unfold ph1
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 4 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phz]
    unfold ph0
    iterate 5 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

lemma l30 (q : ℕ) (hq : 3 ≤ q) :
    ph q 0 (18*q+1) = 24*q+5 ∧ ph q 1 (24*q+5) = 6*q+1 := by
  refine ⟨?_, ?_⟩
  · rw [phz]
    unfold ph0
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 8 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [pho]
    unfold ph1
    iterate 7 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

lemma l31 (q : ℕ) (hq : 3 ≤ q) :
    ph q 1 (18*q-1) = 24*q+5 ∧ ph q 0 (24*q+5) = 6*q+3 := by
  refine ⟨?_, ?_⟩
  · rw [pho]
    unfold ph1
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 4 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phz]
    unfold ph0
    iterate 6 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

lemma l32 (q : ℕ) (hq : 3 ≤ q) :
    ph q 0 (6*q-3) = 24*q+6 ∧ ph q 1 (24*q+6) = 18*q+5 := by
  refine ⟨?_, ?_⟩
  · rw [phz]
    unfold ph0
    iterate 2 refine (if_pos (by omega)).trans ?_
    iterate 2 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 2 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 3 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [pho]
    unfold ph1
    iterate 8 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

lemma l33 (q : ℕ) (hq : 3 ≤ q) :
    ph q 1 (18*q+3) = 24*q+6 ∧ ph q 0 (24*q+6) = 6*q-1 := by
  refine ⟨?_, ?_⟩
  · rw [pho]
    unfold ph1
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 5 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phz]
    unfold ph0
    iterate 7 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

lemma f0 (q : ℕ) (hq : 3 ≤ q) (j : ℕ) (hj : j < q-2) :
    FF (24*q+2) (ph q) (D q) 1 (6 + 4*j) ∧ FF (24*q+2) (ph q) (D q) 1 (6*q-2 - 2*j) ∧ FF (24*q+2) (ph q) (D q) 1 (18*q-2 - 2*j) :=
  tri3 (by omega) (l0 q hq j hj) (by omega) (by omega) (by omega)

lemma f1 (q : ℕ) (hq : 3 ≤ q) (j : ℕ) (hj : j < q-2) :
    FF (24*q+2) (ph q) (D q) 1 (24*q-6 - 4*j) ∧ FF (24*q+2) (ph q) (D q) 1 (6*q+4 + 2*j) ∧ FF (24*q+2) (ph q) (D q) 1 (18*q+6 + 2*j) :=
  tri3 (by omega) (l1 q hq j hj) (by omega) (by omega) (by omega)

lemma f2 (q : ℕ) (hq : 3 ≤ q) (j : ℕ) (hj : j < q-2) :
    FF (24*q+2) (ph q) (D q) 1 (10*q+4 + 2*j) ∧ FF (24*q+2) (ph q) (D q) 1 (24*q-4 - 4*j) ∧ FF (24*q+2) (ph q) (D q) 1 (14*q+4 + 2*j) :=
  tri3 (by omega) (l2 q hq j hj) (by omega) (by omega) (by omega)

lemma f3 (q : ℕ) (hq : 3 ≤ q) (j : ℕ) (hj : j < q-2) :
    FF (24*q+2) (ph q) (D q) 1 (8 + 4*j) ∧ FF (24*q+2) (ph q) (D q) 1 (10*q-2 - 2*j) ∧ FF (24*q+2) (ph q) (D q) 1 (14*q-4 - 2*j) :=
  tri3 (by omega) (l3 q hq j hj) (by omega) (by omega) (by omega)

lemma f4 (q : ℕ) (hq : 3 ≤ q) (j : ℕ) (hj : j < 3*q-3) :
    FF (24*q+2) (ph q) (D q) 0 (10 + 4*j) ∧ FF (24*q+2) (ph q) (D q) 0 (6*q-5 - 2*j) ∧ FF (24*q+2) (ph q) (D q) 1 (18*q-3 - 2*j) :=
  tri3 (by omega) (l4 q hq j hj) (by omega) (by omega) (by omega)

lemma f5 (q : ℕ) (hq : 3 ≤ q) (j : ℕ) (hj : j < 3*q-3) :
    FF (24*q+2) (ph q) (D q) 0 (24*q-10 - 4*j) ∧ FF (24*q+2) (ph q) (D q) 0 (6*q+7 + 2*j) ∧ FF (24*q+2) (ph q) (D q) 1 (18*q+7 + 2*j) :=
  tri3 (by omega) (l5 q hq j hj) (by omega) (by omega) (by omega)

lemma f6 (q : ℕ) (hq : 3 ≤ q) (j : ℕ) (hj : j < 3*q-3) :
    FF (24*q+2) (ph q) (D q) 0 (4 + 4*j) ∧ FF (24*q+2) (ph q) (D q) 0 (18*q-3 - 2*j) ∧ FF (24*q+2) (ph q) (D q) 1 (6*q+1 - 2*j) :=
  tri3 (by omega) (l6 q hq j hj) (by omega) (by omega) (by omega)

lemma f7 (q : ℕ) (hq : 3 ≤ q) (j : ℕ) (hj : j < 3*q-3) :
    FF (24*q+2) (ph q) (D q) 0 (24*q-4 - 4*j) ∧ FF (24*q+2) (ph q) (D q) 0 (18*q+3 + 2*j) ∧ FF (24*q+2) (ph q) (D q) 1 (6*q+5 + 2*j) :=
  tri3 (by omega) (l7 q hq j hj) (by omega) (by omega) (by omega)

lemma f8 (q : ℕ) (hq : 3 ≤ q) :
    FF (24*q+2) (ph q) (D q) 1 (4) ∧ FF (24*q+2) (ph q) (D q) 1 (14*q-2) ∧ FF (24*q+2) (ph q) (D q) 1 (10*q) :=
  tri3 (by omega) (l8 q hq) (by omega) (by omega) (by omega)

lemma f9 (q : ℕ) (hq : 3 ≤ q) :
    FF (24*q+2) (ph q) (D q) 0 (6*q+5) ∧ FF (24*q+2) (ph q) (D q) 1 (18*q+5) ∧ FF (24*q+2) (ph q) (D q) 0 (24*q-6) :=
  tri3 (by omega) (l9 q hq) (by omega) (by omega) (by omega)

lemma f10 (q : ℕ) (hq : 3 ≤ q) :
    FF (24*q+2) (ph q) (D q) 0 (2) ∧ FF (24*q+2) (ph q) (D q) 0 (12*q-8) ∧ FF (24*q+2) (ph q) (D q) 0 (12*q+8) :=
  tri3 (by omega) (l10 q hq) (by omega) (by omega) (by omega)

lemma f11 (q : ℕ) (hq : 3 ≤ q) :
    FF (24*q+2) (ph q) (D q) 0 (12*q-2) ∧ FF (24*q+2) (ph q) (D q) 0 (12*q+1) ∧ FF (24*q+2) (ph q) (D q) 1 (3) :=
  tri3 (by omega) (l11 q hq) (by omega) (by omega) (by omega)

lemma f12 (q : ℕ) (hq : 3 ≤ q) :
    FF (24*q+2) (ph q) (D q) 0 (6) ∧ FF (24*q+2) (ph q) (D q) 0 (12*q-4) ∧ FF (24*q+2) (ph q) (D q) 0 (12*q) :=
  tri3 (by omega) (l12 q hq) (by omega) (by omega) (by omega)

lemma f13 (q : ℕ) (hq : 3 ≤ q) :
    FF (24*q+2) (ph q) (D q) 0 (24*q-3) ∧ FF (24*q+2) (ph q) (D q) 1 (7) ∧ FF (24*q+2) (ph q) (D q) 0 (24*q) :=
  tri3 (by omega) (l13 q hq) (by omega) (by omega) (by omega)

lemma f14 (q : ℕ) (hq : 3 ≤ q) :
    FF (24*q+2) (ph q) (D q) 0 (24*q-2) ∧ FF (24*q+2) (ph q) (D q) 0 (12*q+2) ∧ FF (24*q+2) (ph q) (D q) 0 (12*q+4) :=
  tri3 (by omega) (l14 q hq) (by omega) (by omega) (by omega)

lemma f15 (q : ℕ) (hq : 3 ≤ q) :
    FF (24*q+2) (ph q) (D q) 0 (6*q-1) ∧ FF (24*q+2) (ph q) (D q) 1 (6*q) ∧ FF (24*q+2) (ph q) (D q) 1 (12*q+3) :=
  tri3 (by omega) (l15 q hq) (by omega) (by omega) (by omega)

lemma f16 (q : ℕ) (hq : 3 ≤ q) :
    FF (24*q+2) (ph q) (D q) 0 (18*q-1) ∧ FF (24*q+2) (ph q) (D q) 1 (18*q+4) ∧ FF (24*q+2) (ph q) (D q) 1 (12*q+1) :=
  tri3 (by omega) (l16 q hq) (by omega) (by omega) (by omega)

lemma f17 (q : ℕ) (hq : 3 ≤ q) :
    FF (24*q+2) (ph q) (D q) 1 (4*q+2) ∧ FF (24*q+2) (ph q) (D q) 1 (20*q+4) ∧ FF (24*q+2) (ph q) (D q) 1 (24*q-2) :=
  tri3 (by omega) (l17 q hq) (by omega) (by omega) (by omega)

lemma f18 (q : ℕ) (hq : 3 ≤ q) :
    FF (24*q+2) (ph q) (D q) 1 (8*q) ∧ FF (24*q+2) (ph q) (D q) 1 (2) ∧ FF (24*q+2) (ph q) (D q) 1 (16*q) :=
  tri3 (by omega) (l18 q hq) (by omega) (by omega) (by omega)

lemma f19 (q : ℕ) (hq : 3 ≤ q) :
    FF (24*q+2) (ph q) (D q) 1 (14*q+2) ∧ FF (24*q+2) (ph q) (D q) 1 (4*q-2) ∧ FF (24*q+2) (ph q) (D q) 1 (6*q+2) :=
  tri3 (by omega) (l19 q hq) (by omega) (by omega) (by omega)

lemma f20 (q : ℕ) (hq : 3 ≤ q) :
    FF (24*q+2) (ph q) (D q) 1 (12*q) ∧ FF (24*q+2) (ph q) (D q) 1 (4*q) ∧ FF (24*q+2) (ph q) (D q) 1 (8*q+2) :=
  tri3 (by omega) (l20 q hq) (by omega) (by omega) (by omega)

lemma f21 (q : ℕ) (hq : 3 ≤ q) :
    FF (24*q+2) (ph q) (D q) 0 (24*q-1) ∧ FF (24*q+2) (ph q) (D q) 1 (24*q) ∧ FF (24*q+2) (ph q) (D q) 1 (5) :=
  tri3 (by omega) (l21 q hq) (by omega) (by omega) (by omega)

lemma f22 (q : ℕ) (hq : 3 ≤ q) :
    FF (24*q+2) (ph q) (D q) 1 (20*q+2) ∧ FF (24*q+2) (ph q) (D q) 1 (10*q+2) ∧ FF (24*q+2) (ph q) (D q) 1 (18*q) :=
  tri3 (by omega) (l22 q hq) (by omega) (by omega) (by omega)

lemma f23 (q : ℕ) (hq : 3 ≤ q) :
    FF (24*q+2) (ph q) (D q) 1 (16*q+2) ∧ FF (24*q+2) (ph q) (D q) 1 (14*q) ∧ FF (24*q+2) (ph q) (D q) 1 (18*q+2) :=
  tri3 (by omega) (l23 q hq) (by omega) (by omega) (by omega)

lemma f24 (q : ℕ) (hq : 3 ≤ q) :
    FF (24*q+2) (ph q) (D q) 0 (6*q+1) ∧ FF (24*q+2) (ph q) (D q) 1 (24*q+2) :=
  tri2 (j := 0) (by omega) (by omega) ⟨(l24 q hq).1, (l24 q hq).2.trans (by omega)⟩ (by unfold D; simp) (by omega) (by omega)

lemma f25 (q : ℕ) (hq : 3 ≤ q) :
    FF (24*q+2) (ph q) (D q) 1 (6*q+3) ∧ FF (24*q+2) (ph q) (D q) 0 (24*q+2) :=
  tri2 (j := 0) (by omega) (by omega) ⟨(l25 q hq).1, (l25 q hq).2.trans (by omega)⟩ (by unfold D; simp) (by omega) (by omega)

lemma f26 (q : ℕ) (hq : 3 ≤ q) :
    FF (24*q+2) (ph q) (D q) 0 (12*q+3) ∧ FF (24*q+2) (ph q) (D q) 1 (24*q+3) :=
  tri2 (j := 1) (by omega) (by omega) ⟨(l26 q hq).1, (l26 q hq).2.trans (by omega)⟩ (by unfold D; simp) (by omega) (by omega)

lemma f27 (q : ℕ) (hq : 3 ≤ q) :
    FF (24*q+2) (ph q) (D q) 1 (18*q+1) ∧ FF (24*q+2) (ph q) (D q) 0 (24*q+3) :=
  tri2 (j := 1) (by omega) (by omega) ⟨(l27 q hq).1, (l27 q hq).2.trans (by omega)⟩ (by unfold D; simp) (by omega) (by omega)

lemma f28 (q : ℕ) (hq : 3 ≤ q) :
    FF (24*q+2) (ph q) (D q) 0 (6*q+3) ∧ FF (24*q+2) (ph q) (D q) 1 (24*q+4) :=
  tri2 (j := 2) (by omega) (by omega) ⟨(l28 q hq).1, (l28 q hq).2.trans (by omega)⟩ (by unfold D; simp) (by omega) (by omega)

lemma f29 (q : ℕ) (hq : 3 ≤ q) :
    FF (24*q+2) (ph q) (D q) 1 (12*q-1) ∧ FF (24*q+2) (ph q) (D q) 0 (24*q+4) :=
  tri2 (j := 2) (by omega) (by omega) ⟨(l29 q hq).1, (l29 q hq).2.trans (by omega)⟩ (by unfold D; simp) (by omega) (by omega)

lemma f30 (q : ℕ) (hq : 3 ≤ q) :
    FF (24*q+2) (ph q) (D q) 0 (18*q+1) ∧ FF (24*q+2) (ph q) (D q) 1 (24*q+5) :=
  tri2 (j := 3) (by omega) (by omega) ⟨(l30 q hq).1, (l30 q hq).2.trans (by omega)⟩ (by unfold D; simp) (by omega) (by omega)

lemma f31 (q : ℕ) (hq : 3 ≤ q) :
    FF (24*q+2) (ph q) (D q) 1 (18*q-1) ∧ FF (24*q+2) (ph q) (D q) 0 (24*q+5) :=
  tri2 (j := 3) (by omega) (by omega) ⟨(l31 q hq).1, (l31 q hq).2.trans (by omega)⟩ (by unfold D; simp) (by omega) (by omega)

lemma f32 (q : ℕ) (hq : 3 ≤ q) :
    FF (24*q+2) (ph q) (D q) 0 (6*q-3) ∧ FF (24*q+2) (ph q) (D q) 1 (24*q+6) :=
  tri2 (j := 4) (by omega) (by omega) ⟨(l32 q hq).1, (l32 q hq).2.trans (by omega)⟩ (by unfold D; simp) (by omega) (by omega)

lemma f33 (q : ℕ) (hq : 3 ≤ q) :
    FF (24*q+2) (ph q) (D q) 1 (18*q+3) ∧ FF (24*q+2) (ph q) (D q) 0 (24*q+6) :=
  tri2 (j := 4) (by omega) (by omega) ⟨(l33 q hq).1, (l33 q hq).2.trans (by omega)⟩ (by unfold D; simp) (by omega) (by omega)

end CycSeven.A
end

section
open Equiv
namespace CycSeven.A

/-- Every dart of a ring vertex of parity 0 lies on a ladder or in the core. -/
lemma cov0 (q : ℕ) (hq : 5 ≤ q) (P : ℕ → Prop)
    (h4_0 : ∀ j, j < 3*q-3 → P (10 + 4*j))
    (h4_1 : ∀ j, j < 3*q-3 → P (6*q-5 - 2*j))
    (h5_0 : ∀ j, j < 3*q-3 → P (24*q-10 - 4*j))
    (h5_1 : ∀ j, j < 3*q-3 → P (6*q+7 + 2*j))
    (h6_0 : ∀ j, j < 3*q-3 → P (4 + 4*j))
    (h6_1 : ∀ j, j < 3*q-3 → P (18*q-3 - 2*j))
    (h7_0 : ∀ j, j < 3*q-3 → P (24*q-4 - 4*j))
    (h7_1 : ∀ j, j < 3*q-3 → P (18*q+3 + 2*j))
    (k9_0 : P (6*q+5)) (k9_2 : P (24*q-6)) (k10_0 : P (2)) (k10_1 : P (12*q-8)) (k10_2 : P (12*q+8)) (k11_0 : P (12*q-2)) (k11_1 : P (12*q+1)) (k12_0 : P (6)) (k12_1 : P (12*q-4)) (k12_2 : P (12*q)) (k13_0 : P (24*q-3)) (k13_2 : P (24*q)) (k14_0 : P (24*q-2)) (k14_1 : P (12*q+2)) (k14_2 : P (12*q+4)) (k15_0 : P (6*q-1)) (k16_0 : P (18*q-1)) (k21_0 : P (24*q-1)) (k24_0 : P (6*q+1)) (k25_1 : P (24*q+2)) (k26_0 : P (12*q+3)) (k27_1 : P (24*q+3)) (k28_0 : P (6*q+3)) (k29_1 : P (24*q+4)) (k30_0 : P (18*q+1)) (k31_1 : P (24*q+5)) (k32_0 : P (6*q-3)) (k33_1 : P (24*q+6))
    (x : ℕ) (hx : dom (24*q+2) x) : P x := by
  have cst : ∀ {a b : ℕ}, P a → a = b → P b := fun h e => e ▸ h
  rcases hx with ⟨hlo, hx⟩ | ⟨hlo, hx⟩
  · rcases (show (2 ≤ x ∧ x < 10) ∨ (10 ≤ x ∧ x < 6*q-4) ∨ (6*q-4 ≤ x ∧ x < 6*q+7) ∨ (6*q+7 ≤ x ∧ x < 12*q-11) ∨ (12*q-11 ≤ x ∧ x < 12*q+12) ∨ (12*q+12 ≤ x ∧ x < 18*q-2) ∨ (18*q-2 ≤ x ∧ x < 18*q+3) ∨ (18*q+3 ≤ x ∧ x < 24*q-9) ∨ (24*q-9 ≤ x ∧ x < 24*q+1) by omega) with hr | hr | hr | hr | hr | hr | hr | hr | hr
    · rcases (show x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 6 ∨ x = 7 ∨ x = 8 ∨ x = 9 by omega) with e | e | e | e | e | e | e | e
      · exact cst k10_0 (by omega)
      · exact cst (h4_1 (3*q-4) (by omega)) (by omega)
      · exact cst (h6_0 (0) (by omega)) (by omega)
      · exact cst (h4_1 (3*q-5) (by omega)) (by omega)
      · exact cst k12_0 (by omega)
      · exact cst (h4_1 (3*q-6) (by omega)) (by omega)
      · exact cst (h6_0 (1) (by omega)) (by omega)
      · exact cst (h4_1 (3*q-7) (by omega)) (by omega)
    · rcases (show x%4 = 0 ∨ x%4 = 1 ∨ x%4 = 2 ∨ x%4 = 3 by omega) with e | e | e | e
      · exact cst (h6_0 ((x-(4))/4) (by omega)) (by omega)
      · exact cst (h4_1 (((6*q-5)-x)/2) (by omega)) (by omega)
      · exact cst (h4_0 ((x-(10))/4) (by omega)) (by omega)
      · exact cst (h4_1 (((6*q-5)-x)/2) (by omega)) (by omega)
    · rcases (show x = 6*q-4 ∨ x = 6*q-3 ∨ x = 6*q-2 ∨ x = 6*q-1 ∨ x = 6*q ∨ x = 6*q+1 ∨ x = 6*q+2 ∨ x = 6*q+3 ∨ x = 6*q+4 ∨ x = 6*q+5 ∨ x = 6*q+6 by omega) with e | e | e | e | e | e | e | e | e | e | e
      · rcases (show q%2 = 0 ∨ q%2 = 1 by omega) with c | c
        · exact cst (h6_0 ((x-(4))/4) (by omega)) (by omega)
        · exact cst (h4_0 ((x-(10))/4) (by omega)) (by omega)
      · exact cst k32_0 (by omega)
      · rcases (show q%2 = 0 ∨ q%2 = 1 by omega) with c | c
        · exact cst (h4_0 ((x-(10))/4) (by omega)) (by omega)
        · exact cst (h6_0 ((x-(4))/4) (by omega)) (by omega)
      · exact cst k15_0 (by omega)
      · rcases (show q%2 = 0 ∨ q%2 = 1 by omega) with c | c
        · exact cst (h6_0 ((x-(4))/4) (by omega)) (by omega)
        · exact cst (h4_0 ((x-(10))/4) (by omega)) (by omega)
      · exact cst k24_0 (by omega)
      · rcases (show q%2 = 0 ∨ q%2 = 1 by omega) with c | c
        · exact cst (h4_0 ((x-(10))/4) (by omega)) (by omega)
        · exact cst (h6_0 ((x-(4))/4) (by omega)) (by omega)
      · exact cst k28_0 (by omega)
      · rcases (show q%2 = 0 ∨ q%2 = 1 by omega) with c | c
        · exact cst (h6_0 ((x-(4))/4) (by omega)) (by omega)
        · exact cst (h4_0 ((x-(10))/4) (by omega)) (by omega)
      · exact cst k9_0 (by omega)
      · rcases (show q%2 = 0 ∨ q%2 = 1 by omega) with c | c
        · exact cst (h4_0 ((x-(10))/4) (by omega)) (by omega)
        · exact cst (h6_0 ((x-(4))/4) (by omega)) (by omega)
    · rcases (show x%4 = 0 ∨ x%4 = 1 ∨ x%4 = 2 ∨ x%4 = 3 by omega) with e | e | e | e
      · exact cst (h6_0 ((x-(4))/4) (by omega)) (by omega)
      · exact cst (h5_1 ((x-(6*q+7))/2) (by omega)) (by omega)
      · exact cst (h4_0 ((x-(10))/4) (by omega)) (by omega)
      · exact cst (h5_1 ((x-(6*q+7))/2) (by omega)) (by omega)
    · rcases (show x = 12*q-11 ∨ x = 12*q-10 ∨ x = 12*q-9 ∨ x = 12*q-8 ∨ x = 12*q-7 ∨ x = 12*q-6 ∨ x = 12*q-5 ∨ x = 12*q-4 ∨ x = 12*q-3 ∨ x = 12*q-2 ∨ x = 12*q-1 ∨ x = 12*q ∨ x = 12*q+1 ∨ x = 12*q+2 ∨ x = 12*q+3 ∨ x = 12*q+4 ∨ x = 12*q+5 ∨ x = 12*q+6 ∨ x = 12*q+7 ∨ x = 12*q+8 ∨ x = 12*q+9 ∨ x = 12*q+10 ∨ x = 12*q+11 by omega) with e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e
      · exact cst (h5_1 (3*q-9) (by omega)) (by omega)
      · exact cst (h4_0 (3*q-5) (by omega)) (by omega)
      · exact cst (h5_1 (3*q-8) (by omega)) (by omega)
      · exact cst k10_1 (by omega)
      · exact cst (h5_1 (3*q-7) (by omega)) (by omega)
      · exact cst (h4_0 (3*q-4) (by omega)) (by omega)
      · exact cst (h5_1 (3*q-6) (by omega)) (by omega)
      · exact cst k12_1 (by omega)
      · exact cst (h5_1 (3*q-5) (by omega)) (by omega)
      · exact cst k11_0 (by omega)
      · exact cst (h5_1 (3*q-4) (by omega)) (by omega)
      · exact cst k12_2 (by omega)
      · exact cst k11_1 (by omega)
      · exact cst k14_1 (by omega)
      · exact cst k26_0 (by omega)
      · exact cst k14_2 (by omega)
      · exact cst (h6_1 (3*q-4) (by omega)) (by omega)
      · exact cst (h5_0 (3*q-4) (by omega)) (by omega)
      · exact cst (h6_1 (3*q-5) (by omega)) (by omega)
      · exact cst k10_2 (by omega)
      · exact cst (h6_1 (3*q-6) (by omega)) (by omega)
      · exact cst (h5_0 (3*q-5) (by omega)) (by omega)
      · exact cst (h6_1 (3*q-7) (by omega)) (by omega)
    · rcases (show x%4 = 0 ∨ x%4 = 1 ∨ x%4 = 2 ∨ x%4 = 3 by omega) with e | e | e | e
      · exact cst (h7_0 (((24*q-4)-x)/4) (by omega)) (by omega)
      · exact cst (h6_1 (((18*q-3)-x)/2) (by omega)) (by omega)
      · exact cst (h5_0 (((24*q-10)-x)/4) (by omega)) (by omega)
      · exact cst (h6_1 (((18*q-3)-x)/2) (by omega)) (by omega)
    · rcases (show x = 18*q-2 ∨ x = 18*q-1 ∨ x = 18*q ∨ x = 18*q+1 ∨ x = 18*q+2 by omega) with e | e | e | e | e
      · rcases (show q%2 = 0 ∨ q%2 = 1 by omega) with c | c
        · exact cst (h5_0 (((24*q-10)-x)/4) (by omega)) (by omega)
        · exact cst (h7_0 (((24*q-4)-x)/4) (by omega)) (by omega)
      · exact cst k16_0 (by omega)
      · rcases (show q%2 = 0 ∨ q%2 = 1 by omega) with c | c
        · exact cst (h7_0 (((24*q-4)-x)/4) (by omega)) (by omega)
        · exact cst (h5_0 (((24*q-10)-x)/4) (by omega)) (by omega)
      · exact cst k30_0 (by omega)
      · rcases (show q%2 = 0 ∨ q%2 = 1 by omega) with c | c
        · exact cst (h5_0 (((24*q-10)-x)/4) (by omega)) (by omega)
        · exact cst (h7_0 (((24*q-4)-x)/4) (by omega)) (by omega)
    · rcases (show x%4 = 0 ∨ x%4 = 1 ∨ x%4 = 2 ∨ x%4 = 3 by omega) with e | e | e | e
      · exact cst (h7_0 (((24*q-4)-x)/4) (by omega)) (by omega)
      · exact cst (h7_1 ((x-(18*q+3))/2) (by omega)) (by omega)
      · exact cst (h5_0 (((24*q-10)-x)/4) (by omega)) (by omega)
      · exact cst (h7_1 ((x-(18*q+3))/2) (by omega)) (by omega)
    · rcases (show x = 24*q-9 ∨ x = 24*q-8 ∨ x = 24*q-7 ∨ x = 24*q-6 ∨ x = 24*q-5 ∨ x = 24*q-4 ∨ x = 24*q-3 ∨ x = 24*q-2 ∨ x = 24*q-1 ∨ x = 24*q by omega) with e | e | e | e | e | e | e | e | e | e
      · exact cst (h7_1 (3*q-6) (by omega)) (by omega)
      · exact cst (h7_0 (1) (by omega)) (by omega)
      · exact cst (h7_1 (3*q-5) (by omega)) (by omega)
      · exact cst k9_2 (by omega)
      · exact cst (h7_1 (3*q-4) (by omega)) (by omega)
      · exact cst (h7_0 (0) (by omega)) (by omega)
      · exact cst k13_0 (by omega)
      · exact cst k14_0 (by omega)
      · exact cst k21_0 (by omega)
      · exact cst k13_2 (by omega)
  · rcases (show x = 24*q+2 ∨ x = 24*q+3 ∨ x = 24*q+4 ∨ x = 24*q+5 ∨ x = 24*q+6 by omega) with e | e | e | e | e
    · exact cst k25_1 (by omega)
    · exact cst k27_1 (by omega)
    · exact cst k29_1 (by omega)
    · exact cst k31_1 (by omega)
    · exact cst k33_1 (by omega)

lemma facts0 (q : ℕ) (hq : 5 ≤ q) (x : ℕ) (hx : dom (24*q+2) x) : FF (24*q+2) (ph q) (D q) 0 x :=
  cov0 q hq (fun x => FF (24*q+2) (ph q) (D q) 0 x)
    (fun j hj => (f4 q (by omega) j hj).1)
    (fun j hj => (f4 q (by omega) j hj).2.1)
    (fun j hj => (f5 q (by omega) j hj).1)
    (fun j hj => (f5 q (by omega) j hj).2.1)
    (fun j hj => (f6 q (by omega) j hj).1)
    (fun j hj => (f6 q (by omega) j hj).2.1)
    (fun j hj => (f7 q (by omega) j hj).1)
    (fun j hj => (f7 q (by omega) j hj).2.1)
    (f9 q (by omega)).1
    (f9 q (by omega)).2.2
    (f10 q (by omega)).1
    (f10 q (by omega)).2.1
    (f10 q (by omega)).2.2
    (f11 q (by omega)).1
    (f11 q (by omega)).2.1
    (f12 q (by omega)).1
    (f12 q (by omega)).2.1
    (f12 q (by omega)).2.2
    (f13 q (by omega)).1
    (f13 q (by omega)).2.2
    (f14 q (by omega)).1
    (f14 q (by omega)).2.1
    (f14 q (by omega)).2.2
    (f15 q (by omega)).1
    (f16 q (by omega)).1
    (f21 q (by omega)).1
    (f24 q (by omega)).1
    (f25 q (by omega)).2
    (f26 q (by omega)).1
    (f27 q (by omega)).2
    (f28 q (by omega)).1
    (f29 q (by omega)).2
    (f30 q (by omega)).1
    (f31 q (by omega)).2
    (f32 q (by omega)).1
    (f33 q (by omega)).2
    x hx

end CycSeven.A
end

section
open Equiv
namespace CycSeven.A

set_option maxHeartbeats 4000000 in
theorem conn0 (q : ℕ) (hq : 5 ≤ q) (R : ℕ → ℕ → Prop) (hR : Equivalence R)
    (st : ∀ x, dom (24*q+2) x → R x (ph q 0 x)) :
    ∀ y, dom (24*q+2) y → R 2 y := by
  have cst : ∀ {a b a' b' : ℕ}, R a b → a = a' → b = b' → R a' b' := fun h e1 e2 => e1 ▸ e2 ▸ h
  have tr : ∀ {a b c : ℕ}, R a b → R b c → R a c := fun h1 h2 => hR.trans h1 h2
  have e4_0 : ∀ j, j < 3*q-3 → R (10 + 4*j) (6*q+5 + 2*j) := by
    intro j hj
    exact cst (st (10 + 4*j) (by unfold dom; omega)) rfl (l4 q (by omega) j hj).1
  have e4_1 : ∀ j, j < 3*q-3 → R (6*q-5 - 2*j) (24*q-8 - 4*j) := by
    intro j hj
    exact cst (st (6*q-5 - 2*j) (by unfold dom; omega)) rfl (l4 q (by omega) j hj).2.1
  have e5_0 : ∀ j, j < 3*q-3 → R (24*q-10 - 4*j) (6*q-5 - 2*j) := by
    intro j hj
    exact cst (st (24*q-10 - 4*j) (by unfold dom; omega)) rfl (l5 q (by omega) j hj).1
  have e5_1 : ∀ j, j < 3*q-3 → R (6*q+7 + 2*j) (12 + 4*j) := by
    intro j hj
    exact cst (st (6*q+7 + 2*j) (by unfold dom; omega)) rfl (l5 q (by omega) j hj).2.1
  have e6_0 : ∀ j, j < 3*q-3 → R (4 + 4*j) (18*q+1 + 2*j) := by
    intro j hj
    exact cst (st (4 + 4*j) (by unfold dom; omega)) rfl (l6 q (by omega) j hj).1
  have e6_1 : ∀ j, j < 3*q-3 → R (18*q-3 - 2*j) (24*q-2 - 4*j) := by
    intro j hj
    exact cst (st (18*q-3 - 2*j) (by unfold dom; omega)) rfl (l6 q (by omega) j hj).2.1
  have e7_0 : ∀ j, j < 3*q-3 → R (24*q-4 - 4*j) (18*q-3 - 2*j) := by
    intro j hj
    exact cst (st (24*q-4 - 4*j) (by unfold dom; omega)) rfl (l7 q (by omega) j hj).1
  have e7_1 : ∀ j, j < 3*q-3 → R (18*q+3 + 2*j) (6 + 4*j) := by
    intro j hj
    exact cst (st (18*q+3 + 2*j) (by unfold dom; omega)) rfl (l7 q (by omega) j hj).2.1
  have g4_0 : ∀ j, j + 1 < 3*q-4 → R (10 + 4*(j+1)) (10 + 4*(j+0)) := by
    intro j hj
    have w0 : R (10 + 4*(j+1)) (6*q+5 + 2*(j+1)) := cst (e4_0 (j+1) (by omega)) (by omega) (by omega)
    have w1 : R (6*q+5 + 2*(j+1)) (12 + 4*(j+0)) := cst (e5_1 (j+0) (by omega)) (by omega) (by omega)
    have w2 : R (12 + 4*(j+0)) (18*q+1 + 2*(j+2)) := cst (e6_0 (j+2) (by omega)) (by omega) (by omega)
    have w3 : R (18*q+1 + 2*(j+2)) (6 + 4*(j+1)) := cst (e7_1 (j+1) (by omega)) (by omega) (by omega)
    exact cst (tr (tr (tr w0 w1) w2) w3) rfl (by omega)
  have G4_0 : ∀ j, j + 1 ≤ 3*q-4 → R (10 + 4*(0)) (10 + 4*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g4_0 j (by omega)
      exact tr i (cst (hR.symm w) (by omega) (by omega))
  have g4_1 : ∀ j, j + 1 < 3*q-4 → R (6*q-5 - 2*(j+1)) (6*q-5 - 2*(j+0)) := by
    intro j hj
    have w0 : R (6*q-5 - 2*(j+1)) (24*q-8 - 4*(j+1)) := cst (e4_1 (j+1) (by omega)) (by omega) (by omega)
    have w1 : R (24*q-8 - 4*(j+1)) (18*q-3 - 2*(j+2)) := cst (e7_0 (j+2) (by omega)) (by omega) (by omega)
    have w2 : R (18*q-3 - 2*(j+2)) (24*q-2 - 4*(j+2)) := cst (e6_1 (j+2) (by omega)) (by omega) (by omega)
    have w3 : R (24*q-2 - 4*(j+2)) (6*q-5 - 2*(j+0)) := cst (e5_0 (j+0) (by omega)) (by omega) (by omega)
    exact cst (tr (tr (tr w0 w1) w2) w3) rfl (by omega)
  have G4_1 : ∀ j, j + 1 ≤ 3*q-4 → R (6*q-5 - 2*(0)) (6*q-5 - 2*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g4_1 j (by omega)
      exact tr i (cst (hR.symm w) (by omega) (by omega))
  have g5_0 : ∀ j, j + 1 < 3*q-4 → R (24*q-10 - 4*(j+1)) (24*q-10 - 4*(j+0)) := by
    intro j hj
    have w0 : R (24*q-10 - 4*(j+1)) (6*q-5 - 2*(j+1)) := cst (e5_0 (j+1) (by omega)) (by omega) (by omega)
    have w1 : R (6*q-5 - 2*(j+1)) (24*q-8 - 4*(j+1)) := cst (e4_1 (j+1) (by omega)) (by omega) (by omega)
    have w2 : R (24*q-8 - 4*(j+1)) (18*q-3 - 2*(j+2)) := cst (e7_0 (j+2) (by omega)) (by omega) (by omega)
    have w3 : R (18*q-3 - 2*(j+2)) (24*q-2 - 4*(j+2)) := cst (e6_1 (j+2) (by omega)) (by omega) (by omega)
    exact cst (tr (tr (tr w0 w1) w2) w3) rfl (by omega)
  have G5_0 : ∀ j, j + 1 ≤ 3*q-4 → R (24*q-10 - 4*(0)) (24*q-10 - 4*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g5_0 j (by omega)
      exact tr i (cst (hR.symm w) (by omega) (by omega))
  have g5_1 : ∀ j, j + 1 < 3*q-5 → R (6*q+7 + 2*(j+1)) (6*q+7 + 2*(j+0)) := by
    intro j hj
    have w0 : R (6*q+7 + 2*(j+1)) (12 + 4*(j+1)) := cst (e5_1 (j+1) (by omega)) (by omega) (by omega)
    have w1 : R (12 + 4*(j+1)) (18*q+1 + 2*(j+3)) := cst (e6_0 (j+3) (by omega)) (by omega) (by omega)
    have w2 : R (18*q+1 + 2*(j+3)) (6 + 4*(j+2)) := cst (e7_1 (j+2) (by omega)) (by omega) (by omega)
    have w3 : R (6 + 4*(j+2)) (6*q+5 + 2*(j+1)) := cst (e4_0 (j+1) (by omega)) (by omega) (by omega)
    exact cst (tr (tr (tr w0 w1) w2) w3) rfl (by omega)
  have G5_1 : ∀ j, j + 1 ≤ 3*q-5 → R (6*q+7 + 2*(0)) (6*q+7 + 2*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g5_1 j (by omega)
      exact tr i (cst (hR.symm w) (by omega) (by omega))
  have g6_0 : ∀ j, j + 3 < 3*q-3 → R (4 + 4*(j+3)) (4 + 4*(j+2)) := by
    intro j hj
    have w0 : R (4 + 4*(j+3)) (18*q+1 + 2*(j+3)) := cst (e6_0 (j+3) (by omega)) (by omega) (by omega)
    have w1 : R (18*q+1 + 2*(j+3)) (6 + 4*(j+2)) := cst (e7_1 (j+2) (by omega)) (by omega) (by omega)
    have w2 : R (6 + 4*(j+2)) (6*q+5 + 2*(j+1)) := cst (e4_0 (j+1) (by omega)) (by omega) (by omega)
    have w3 : R (6*q+5 + 2*(j+1)) (12 + 4*(j+0)) := cst (e5_1 (j+0) (by omega)) (by omega) (by omega)
    exact cst (tr (tr (tr w0 w1) w2) w3) rfl (by omega)
  have G6_0 : ∀ j, j + 3 ≤ 3*q-3 → R (4 + 4*(2)) (4 + 4*(j+2)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g6_0 j (by omega)
      exact tr i (cst (hR.symm w) (by omega) (by omega))
  have g6_1 : ∀ j, j + 2 < 3*q-3 → R (18*q-3 - 2*(j+2)) (18*q-3 - 2*(j+1)) := by
    intro j hj
    have w0 : R (18*q-3 - 2*(j+2)) (24*q-2 - 4*(j+2)) := cst (e6_1 (j+2) (by omega)) (by omega) (by omega)
    have w1 : R (24*q-2 - 4*(j+2)) (6*q-5 - 2*(j+0)) := cst (e5_0 (j+0) (by omega)) (by omega) (by omega)
    have w2 : R (6*q-5 - 2*(j+0)) (24*q-8 - 4*(j+0)) := cst (e4_1 (j+0) (by omega)) (by omega) (by omega)
    have w3 : R (24*q-8 - 4*(j+0)) (18*q-3 - 2*(j+1)) := cst (e7_0 (j+1) (by omega)) (by omega) (by omega)
    exact cst (tr (tr (tr w0 w1) w2) w3) rfl (by omega)
  have G6_1 : ∀ j, j + 2 ≤ 3*q-3 → R (18*q-3 - 2*(1)) (18*q-3 - 2*(j+1)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g6_1 j (by omega)
      exact tr i (cst (hR.symm w) (by omega) (by omega))
  have g7_0 : ∀ j, j + 2 < 3*q-3 → R (24*q-4 - 4*(j+2)) (24*q-4 - 4*(j+1)) := by
    intro j hj
    have w0 : R (24*q-4 - 4*(j+2)) (18*q-3 - 2*(j+2)) := cst (e7_0 (j+2) (by omega)) (by omega) (by omega)
    have w1 : R (18*q-3 - 2*(j+2)) (24*q-2 - 4*(j+2)) := cst (e6_1 (j+2) (by omega)) (by omega) (by omega)
    have w2 : R (24*q-2 - 4*(j+2)) (6*q-5 - 2*(j+0)) := cst (e5_0 (j+0) (by omega)) (by omega) (by omega)
    have w3 : R (6*q-5 - 2*(j+0)) (24*q-8 - 4*(j+0)) := cst (e4_1 (j+0) (by omega)) (by omega) (by omega)
    exact cst (tr (tr (tr w0 w1) w2) w3) rfl (by omega)
  have G7_0 : ∀ j, j + 2 ≤ 3*q-3 → R (24*q-4 - 4*(1)) (24*q-4 - 4*(j+1)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g7_0 j (by omega)
      exact tr i (cst (hR.symm w) (by omega) (by omega))
  have g7_1 : ∀ j, j + 2 < 3*q-3 → R (18*q+3 + 2*(j+2)) (18*q+3 + 2*(j+1)) := by
    intro j hj
    have w0 : R (18*q+3 + 2*(j+2)) (6 + 4*(j+2)) := cst (e7_1 (j+2) (by omega)) (by omega) (by omega)
    have w1 : R (6 + 4*(j+2)) (6*q+5 + 2*(j+1)) := cst (e4_0 (j+1) (by omega)) (by omega) (by omega)
    have w2 : R (6*q+5 + 2*(j+1)) (12 + 4*(j+0)) := cst (e5_1 (j+0) (by omega)) (by omega) (by omega)
    have w3 : R (12 + 4*(j+0)) (18*q+1 + 2*(j+2)) := cst (e6_0 (j+2) (by omega)) (by omega) (by omega)
    exact cst (tr (tr (tr w0 w1) w2) w3) rfl (by omega)
  have G7_1 : ∀ j, j + 2 ≤ 3*q-3 → R (18*q+3 + 2*(1)) (18*q+3 + 2*(j+1)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g7_1 j (by omega)
      exact tr i (cst (hR.symm w) (by omega) (by omega))
  have n0 : R 2 (2) := hR.refl _
  have n1 : R 2 (12*q-6) := tr n0 (cst (st (2) (by unfold dom; omega)) rfl (l10 q (by omega)).1 : R (2) (12*q-6))
  have n2 : R 2 (24*q-3) := tr n0 (hR.symm (cst (st (24*q-3) (by unfold dom; omega)) rfl (l13 q (by omega)).1 : R (24*q-3) (2)))
  have n3 : R 2 (12*q-3) := tr n1 (cst (e4_0 (3*q-4) (by omega)) (by omega) (by omega) : R (12*q-6) (12*q-3))
  have n4 : R 2 (24*q-1) := tr n2 (hR.symm (cst (st (24*q-1) (by unfold dom; omega)) rfl (l21 q (by omega)).1 : R (24*q-1) (24*q-3)))
  have n5 : R 2 (12*q-8) := tr n3 (cst (e5_1 (3*q-5) (by omega)) (by omega) (by omega) : R (12*q-3) (12*q-8))
  have n6 : R 2 (12*q-2) := tr n4 (hR.symm (cst (st (12*q-2) (by unfold dom; omega)) rfl (l11 q (by omega)).1 : R (12*q-2) (24*q-1)))
  have n7 : R 2 (24*q) := tr n5 (cst (st (12*q-8) (by unfold dom; omega)) rfl (l10 q (by omega)).2.1 : R (12*q-8) (24*q))
  have n8 : R 2 (24*q-2) := tr n6 (hR.symm (cst (st (24*q-2) (by unfold dom; omega)) rfl (l14 q (by omega)).1 : R (24*q-2) (12*q-2)))
  have n9 : R 2 (24*q-5) := tr n7 (cst (st (24*q) (by unfold dom; omega)) rfl (l13 q (by omega)).2.2 : R (24*q) (24*q-5))
  have n10 : R 2 (18*q-3) := tr n8 (hR.symm (cst (e6_1 (0) (by omega)) (by omega) (by omega) : R (18*q-3) (24*q-2)))
  have n11 : R 2 (18*q+5) := tr n9 (hR.symm (cst (G7_1 (3*q-5) (by omega)) (by omega) (by omega) : R (18*q+5) (24*q-5)))
  have n12 : R 2 (24*q-4) := tr n10 (hR.symm (cst (e7_0 (0) (by omega)) (by omega) (by omega) : R (24*q-4) (18*q-3)))
  have n13 : R 2 (12) := tr n11 (hR.symm (cst (e6_0 (2) (by omega)) (by omega) (by omega) : R (12) (18*q+5)))
  have n14 : R 2 (10) := tr n11 (cst (e7_1 (1) (by omega)) (by omega) (by omega) : R (18*q+5) (10))
  have n15 : R 2 (12*q-4) := tr n12 (hR.symm (cst (st (12*q-4) (by unfold dom; omega)) rfl (l12 q (by omega)).2.1 : R (12*q-4) (24*q-4)))
  have n16 : R 2 (6*q+7) := tr n13 (hR.symm (cst (e5_1 (0) (by omega)) (by omega) (by omega) : R (6*q+7) (12)))
  have n17 : R 2 (6*q+5) := tr n14 (cst (e4_0 (0) (by omega)) (by omega) (by omega) : R (10) (6*q+5))
  have n18 : R 2 (12*q-1) := tr n15 (hR.symm (cst (e5_1 (3*q-4) (by omega)) (by omega) (by omega) : R (12*q-1) (12*q-4)))
  have n19 : R 2 (8) := tr n17 (cst (st (6*q+5) (by unfold dom; omega)) rfl (l9 q (by omega)).1 : R (6*q+5) (8))
  have n20 : R 2 (6*q-1) := tr n18 (hR.symm (cst (st (6*q-1) (by unfold dom; omega)) rfl (l15 q (by omega)).1 : R (6*q-1) (12*q-1)))
  have n21 : R 2 (18*q+3) := tr n19 (cst (e6_0 (1) (by omega)) (by omega) (by omega) : R (8) (18*q+3))
  have n22 : R 2 (24*q+6) := tr n20 (hR.symm (cst (st (24*q+6) (by unfold dom; omega)) rfl (l33 q (by omega)).2 : R (24*q+6) (6*q-1)))
  have n23 : R 2 (6) := tr n21 (cst (e7_1 (0) (by omega)) (by omega) (by omega) : R (18*q+3) (6))
  have n24 : R 2 (6*q-3) := tr n22 (hR.symm (cst (st (6*q-3) (by unfold dom; omega)) rfl (l32 q (by omega)).1 : R (6*q-3) (24*q+6)))
  have n25 : R 2 (12*q+2) := tr n23 (cst (st (6) (by unfold dom; omega)) rfl (l12 q (by omega)).1 : R (6) (12*q+2))
  have n26 : R 2 (24*q-6) := tr n24 (hR.symm (cst (st (24*q-6) (by unfold dom; omega)) rfl (l9 q (by omega)).2.2 : R (24*q-6) (6*q-3)))
  have n27 : R 2 (4) := tr n25 (cst (st (12*q+2) (by unfold dom; omega)) rfl (l14 q (by omega)).2.1 : R (12*q+2) (4))
  have n28 : R 2 (18*q-5) := tr n26 (hR.symm (cst (e6_1 (1) (by omega)) (by omega) (by omega) : R (18*q-5) (24*q-6)))
  have n29 : R 2 (18*q+1) := tr n27 (cst (e6_0 (0) (by omega)) (by omega) (by omega) : R (4) (18*q+1))
  have n30 : R 2 (12*q+5) := tr n28 (cst (G6_1 (3*q-5) (by omega)) (by omega) (by omega) : R (18*q-5) (12*q+5))
  have n31 : R 2 (24*q-8) := tr n28 (hR.symm (cst (e7_0 (1) (by omega)) (by omega) (by omega) : R (24*q-8) (18*q-5)))
  have n32 : R 2 (24*q+5) := tr n29 (cst (st (18*q+1) (by unfold dom; omega)) rfl (l30 q (by omega)).1 : R (18*q+1) (24*q+5))
  have n33 : R 2 (12*q+12) := tr n30 (hR.symm (cst (e7_0 (3*q-4) (by omega)) (by omega) (by omega) : R (12*q+12) (12*q+5)))
  have n34 : R 2 (6*q-5) := tr n31 (hR.symm (cst (e4_1 (0) (by omega)) (by omega) (by omega) : R (6*q-5) (24*q-8)))
  have n35 : R 2 (6*q+3) := tr n32 (cst (st (24*q+5) (by unfold dom; omega)) rfl (l31 q (by omega)).2 : R (24*q+5) (6*q+3))
  have n36 : R 2 (5) := tr n33 (hR.symm (cst (e4_1 (3*q-5) (by omega)) (by omega) (by omega) : R (5) (12*q+12)))
  have n37 : R 2 (24*q-10) := tr n34 (hR.symm (cst (e5_0 (0) (by omega)) (by omega) (by omega) : R (24*q-10) (6*q-5)))
  have n38 : R 2 (24*q+4) := tr n35 (cst (st (6*q+3) (by unfold dom; omega)) rfl (l28 q (by omega)).1 : R (6*q+3) (24*q+4))
  have n39 : R 2 (12*q+10) := tr n36 (hR.symm (cst (e5_0 (3*q-5) (by omega)) (by omega) (by omega) : R (12*q+10) (5)))
  have n40 : R 2 (12*q+3) := tr n38 (cst (st (24*q+4) (by unfold dom; omega)) rfl (l29 q (by omega)).2 : R (24*q+4) (12*q+3))
  have n41 : R 2 (12*q+8) := tr n39 (hR.symm (cst (st (12*q+8) (by unfold dom; omega)) rfl (l10 q (by omega)).2.2 : R (12*q+8) (12*q+10)))
  have n42 : R 2 (24*q+3) := tr n40 (cst (st (12*q+3) (by unfold dom; omega)) rfl (l26 q (by omega)).1 : R (12*q+3) (24*q+3))
  have n43 : R 2 (3) := tr n41 (hR.symm (cst (e4_1 (3*q-4) (by omega)) (by omega) (by omega) : R (3) (12*q+8)))
  have n44 : R 2 (6*q+1) := tr n42 (cst (st (24*q+3) (by unfold dom; omega)) rfl (l27 q (by omega)).2 : R (24*q+3) (6*q+1))
  have n45 : R 2 (12*q+6) := tr n43 (hR.symm (cst (e5_0 (3*q-4) (by omega)) (by omega) (by omega) : R (12*q+6) (3)))
  have n46 : R 2 (24*q+2) := tr n44 (cst (st (6*q+1) (by unfold dom; omega)) rfl (l24 q (by omega)).1 : R (6*q+1) (24*q+2))
  have n47 : R 2 (12*q) := tr n45 (hR.symm (cst (st (12*q) (by unfold dom; omega)) rfl (l12 q (by omega)).2.2 : R (12*q) (12*q+6)))
  have n48 : R 2 (18*q-1) := tr n46 (cst (st (24*q+2) (by unfold dom; omega)) rfl (l25 q (by omega)).2 : R (24*q+2) (18*q-1))
  have n49 : R 2 (12*q+4) := tr n47 (hR.symm (cst (st (12*q+4) (by unfold dom; omega)) rfl (l14 q (by omega)).2.2 : R (12*q+4) (12*q)))
  have n50 : R 2 (12*q+1) := tr n48 (cst (st (18*q-1) (by unfold dom; omega)) rfl (l16 q (by omega)).1 : R (18*q-1) (12*q+1))
  have A4_0 : ∀ j, j < 3*q-3 → R 2 (10 + 4*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ 3*q-5) ∨ j = 3*q-4 by omega) with e | e
    · exact tr n14 (cst (G4_0 (j-0) (by omega)) (by omega) (by omega))
    · exact cst n1 rfl (by omega)
  have A4_1 : ∀ j, j < 3*q-3 → R 2 (6*q-5 - 2*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ 3*q-5) ∨ j = 3*q-4 by omega) with e | e
    · exact tr n34 (cst (G4_1 (j-0) (by omega)) (by omega) (by omega))
    · exact cst n43 rfl (by omega)
  have A5_0 : ∀ j, j < 3*q-3 → R 2 (24*q-10 - 4*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ 3*q-5) ∨ j = 3*q-4 by omega) with e | e
    · exact tr n37 (cst (G5_0 (j-0) (by omega)) (by omega) (by omega))
    · exact cst n45 rfl (by omega)
  have A5_1 : ∀ j, j < 3*q-3 → R 2 (6*q+7 + 2*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ 3*q-6) ∨ j = 3*q-5 ∨ j = 3*q-4 by omega) with e | e | e
    · exact tr n16 (cst (G5_1 (j-0) (by omega)) (by omega) (by omega))
    · exact cst n3 rfl (by omega)
    · exact cst n18 rfl (by omega)
  have A6_0 : ∀ j, j < 3*q-3 → R 2 (4 + 4*j) := by
    intro j hj
    rcases (show (2 ≤ j ∧ j ≤ 3*q-4) ∨ j = 0 ∨ j = 1 by omega) with e | e | e
    · exact tr n13 (cst (G6_0 (j-2) (by omega)) (by omega) (by omega))
    · exact cst n27 rfl (by omega)
    · exact cst n19 rfl (by omega)
  have A6_1 : ∀ j, j < 3*q-3 → R 2 (18*q-3 - 2*j) := by
    intro j hj
    rcases (show (1 ≤ j ∧ j ≤ 3*q-4) ∨ j = 0 by omega) with e | e
    · exact tr n28 (cst (G6_1 (j-1) (by omega)) (by omega) (by omega))
    · exact cst n10 rfl (by omega)
  have A7_0 : ∀ j, j < 3*q-3 → R 2 (24*q-4 - 4*j) := by
    intro j hj
    rcases (show (1 ≤ j ∧ j ≤ 3*q-4) ∨ j = 0 by omega) with e | e
    · exact tr n31 (cst (G7_0 (j-1) (by omega)) (by omega) (by omega))
    · exact cst n12 rfl (by omega)
  have A7_1 : ∀ j, j < 3*q-3 → R 2 (18*q+3 + 2*j) := by
    intro j hj
    rcases (show (1 ≤ j ∧ j ≤ 3*q-4) ∨ j = 0 by omega) with e | e
    · exact tr n11 (cst (G7_1 (j-1) (by omega)) (by omega) (by omega))
    · exact cst n21 rfl (by omega)
  exact cov0 q hq (fun y => R 2 y) A4_0 A4_1 A5_0 A5_1 A6_0 A6_1 A7_0 A7_1
    n17 n26 n0 n5 n41 n6 n50 n23 n15 n47 n2 n7 n8 n25 n49 n20 n48 n4 n44 n46 n40 n42 n35 n38 n29 n32 n24 n22

end CycSeven.A
end

section
open Equiv
namespace CycSeven.A

/-- Every dart of a ring vertex of parity 1 lies on a ladder or in the core. -/
lemma cov1 (q : ℕ) (hq : 5 ≤ q) (P : ℕ → Prop)
    (h0_0 : ∀ j, j < q-2 → P (6 + 4*j))
    (h0_1 : ∀ j, j < q-2 → P (6*q-2 - 2*j))
    (h0_2 : ∀ j, j < q-2 → P (18*q-2 - 2*j))
    (h1_0 : ∀ j, j < q-2 → P (24*q-6 - 4*j))
    (h1_1 : ∀ j, j < q-2 → P (6*q+4 + 2*j))
    (h1_2 : ∀ j, j < q-2 → P (18*q+6 + 2*j))
    (h2_0 : ∀ j, j < q-2 → P (10*q+4 + 2*j))
    (h2_1 : ∀ j, j < q-2 → P (24*q-4 - 4*j))
    (h2_2 : ∀ j, j < q-2 → P (14*q+4 + 2*j))
    (h3_0 : ∀ j, j < q-2 → P (8 + 4*j))
    (h3_1 : ∀ j, j < q-2 → P (10*q-2 - 2*j))
    (h3_2 : ∀ j, j < q-2 → P (14*q-4 - 2*j))
    (h4_2 : ∀ j, j < 3*q-3 → P (18*q-3 - 2*j))
    (h5_2 : ∀ j, j < 3*q-3 → P (18*q+7 + 2*j))
    (h6_2 : ∀ j, j < 3*q-3 → P (6*q+1 - 2*j))
    (h7_2 : ∀ j, j < 3*q-3 → P (6*q+5 + 2*j))
    (k8_0 : P (4)) (k8_1 : P (14*q-2)) (k8_2 : P (10*q)) (k9_1 : P (18*q+5)) (k11_2 : P (3)) (k13_1 : P (7)) (k15_1 : P (6*q)) (k15_2 : P (12*q+3)) (k16_1 : P (18*q+4)) (k16_2 : P (12*q+1)) (k17_0 : P (4*q+2)) (k17_1 : P (20*q+4)) (k17_2 : P (24*q-2)) (k18_0 : P (8*q)) (k18_1 : P (2)) (k18_2 : P (16*q)) (k19_0 : P (14*q+2)) (k19_1 : P (4*q-2)) (k19_2 : P (6*q+2)) (k20_0 : P (12*q)) (k20_1 : P (4*q)) (k20_2 : P (8*q+2)) (k21_1 : P (24*q)) (k21_2 : P (5)) (k22_0 : P (20*q+2)) (k22_1 : P (10*q+2)) (k22_2 : P (18*q)) (k23_0 : P (16*q+2)) (k23_1 : P (14*q)) (k23_2 : P (18*q+2)) (k24_1 : P (24*q+2)) (k25_0 : P (6*q+3)) (k26_1 : P (24*q+3)) (k27_0 : P (18*q+1)) (k28_1 : P (24*q+4)) (k29_0 : P (12*q-1)) (k30_1 : P (24*q+5)) (k31_0 : P (18*q-1)) (k32_1 : P (24*q+6)) (k33_0 : P (18*q+3))
    (x : ℕ) (hx : dom (24*q+2) x) : P x := by
  have cst : ∀ {a b : ℕ}, P a → a = b → P b := fun h e => e ▸ h
  rcases hx with ⟨hlo, hx⟩ | ⟨hlo, hx⟩
  · rcases (show (2 ≤ x ∧ x < 9) ∨ (9 ≤ x ∧ x < 4*q-5) ∨ (4*q-5 ≤ x ∧ x < 4*q+4) ∨ (4*q+4 ≤ x ∧ x < 6*q-1) ∨ (6*q-1 ≤ x ∧ x < 6*q+5) ∨ (6*q+5 ≤ x ∧ x < 8*q-1) ∨ (8*q-1 ≤ x ∧ x < 8*q+4) ∨ (8*q+4 ≤ x ∧ x < 10*q-1) ∨ (10*q-1 ≤ x ∧ x < 10*q+4) ∨ (10*q+4 ≤ x ∧ x < 12*q-2) ∨ (12*q-2 ≤ x ∧ x < 12*q+5) ∨ (12*q+5 ≤ x ∧ x < 14*q-3) ∨ (14*q-3 ≤ x ∧ x < 14*q+4) ∨ (14*q+4 ≤ x ∧ x < 16*q-1) ∨ (16*q-1 ≤ x ∧ x < 16*q+4) ∨ (16*q+4 ≤ x ∧ x < 18*q-2) ∨ (18*q-2 ≤ x ∧ x < 18*q+7) ∨ (18*q+7 ≤ x ∧ x < 20*q+1) ∨ (20*q+1 ≤ x ∧ x < 20*q+8) ∨ (20*q+8 ≤ x ∧ x < 24*q-5) ∨ (24*q-5 ≤ x ∧ x < 24*q+1) by omega) with hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr
    · rcases (show x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 6 ∨ x = 7 ∨ x = 8 by omega) with e | e | e | e | e | e | e
      · exact cst k18_1 (by omega)
      · exact cst k11_2 (by omega)
      · exact cst k8_0 (by omega)
      · exact cst k21_2 (by omega)
      · exact cst (h0_0 (0) (by omega)) (by omega)
      · exact cst k13_1 (by omega)
      · exact cst (h3_0 (0) (by omega)) (by omega)
    · rcases (show x%4 = 0 ∨ x%4 = 1 ∨ x%4 = 2 ∨ x%4 = 3 by omega) with e | e | e | e
      · exact cst (h3_0 ((x-(8))/4) (by omega)) (by omega)
      · exact cst (h6_2 (((6*q+1)-x)/2) (by omega)) (by omega)
      · exact cst (h0_0 ((x-(6))/4) (by omega)) (by omega)
      · exact cst (h6_2 (((6*q+1)-x)/2) (by omega)) (by omega)
    · rcases (show x = 4*q-5 ∨ x = 4*q-4 ∨ x = 4*q-3 ∨ x = 4*q-2 ∨ x = 4*q-1 ∨ x = 4*q ∨ x = 4*q+1 ∨ x = 4*q+2 ∨ x = 4*q+3 by omega) with e | e | e | e | e | e | e | e | e
      · exact cst (h6_2 (q+3) (by omega)) (by omega)
      · exact cst (h3_0 (q-3) (by omega)) (by omega)
      · exact cst (h6_2 (q+2) (by omega)) (by omega)
      · exact cst k19_1 (by omega)
      · exact cst (h6_2 (q+1) (by omega)) (by omega)
      · exact cst k20_1 (by omega)
      · exact cst (h6_2 (q) (by omega)) (by omega)
      · exact cst k17_0 (by omega)
      · exact cst (h6_2 (q-1) (by omega)) (by omega)
    · rcases (show x%4 = 0 ∨ x%4 = 1 ∨ x%4 = 2 ∨ x%4 = 3 by omega) with e | e | e | e
      · exact cst (h0_1 (((6*q-2)-x)/2) (by omega)) (by omega)
      · exact cst (h6_2 (((6*q+1)-x)/2) (by omega)) (by omega)
      · exact cst (h0_1 (((6*q-2)-x)/2) (by omega)) (by omega)
      · exact cst (h6_2 (((6*q+1)-x)/2) (by omega)) (by omega)
    · rcases (show x = 6*q-1 ∨ x = 6*q ∨ x = 6*q+1 ∨ x = 6*q+2 ∨ x = 6*q+3 ∨ x = 6*q+4 by omega) with e | e | e | e | e | e
      · exact cst (h6_2 (1) (by omega)) (by omega)
      · exact cst k15_1 (by omega)
      · exact cst (h6_2 (0) (by omega)) (by omega)
      · exact cst k19_2 (by omega)
      · exact cst k25_0 (by omega)
      · exact cst (h1_1 (0) (by omega)) (by omega)
    · rcases (show x%4 = 0 ∨ x%4 = 1 ∨ x%4 = 2 ∨ x%4 = 3 by omega) with e | e | e | e
      · exact cst (h1_1 ((x-(6*q+4))/2) (by omega)) (by omega)
      · exact cst (h7_2 ((x-(6*q+5))/2) (by omega)) (by omega)
      · exact cst (h1_1 ((x-(6*q+4))/2) (by omega)) (by omega)
      · exact cst (h7_2 ((x-(6*q+5))/2) (by omega)) (by omega)
    · rcases (show x = 8*q-1 ∨ x = 8*q ∨ x = 8*q+1 ∨ x = 8*q+2 ∨ x = 8*q+3 by omega) with e | e | e | e | e
      · exact cst (h7_2 (q-3) (by omega)) (by omega)
      · exact cst k18_0 (by omega)
      · exact cst (h7_2 (q-2) (by omega)) (by omega)
      · exact cst k20_2 (by omega)
      · exact cst (h7_2 (q-1) (by omega)) (by omega)
    · rcases (show x%4 = 0 ∨ x%4 = 1 ∨ x%4 = 2 ∨ x%4 = 3 by omega) with e | e | e | e
      · exact cst (h3_1 (((10*q-2)-x)/2) (by omega)) (by omega)
      · exact cst (h7_2 ((x-(6*q+5))/2) (by omega)) (by omega)
      · exact cst (h3_1 (((10*q-2)-x)/2) (by omega)) (by omega)
      · exact cst (h7_2 ((x-(6*q+5))/2) (by omega)) (by omega)
    · rcases (show x = 10*q-1 ∨ x = 10*q ∨ x = 10*q+1 ∨ x = 10*q+2 ∨ x = 10*q+3 by omega) with e | e | e | e | e
      · exact cst (h7_2 (2*q-3) (by omega)) (by omega)
      · exact cst k8_2 (by omega)
      · exact cst (h7_2 (2*q-2) (by omega)) (by omega)
      · exact cst k22_1 (by omega)
      · exact cst (h7_2 (2*q-1) (by omega)) (by omega)
    · rcases (show x%4 = 0 ∨ x%4 = 1 ∨ x%4 = 2 ∨ x%4 = 3 by omega) with e | e | e | e
      · exact cst (h2_0 ((x-(10*q+4))/2) (by omega)) (by omega)
      · exact cst (h7_2 ((x-(6*q+5))/2) (by omega)) (by omega)
      · exact cst (h2_0 ((x-(10*q+4))/2) (by omega)) (by omega)
      · exact cst (h7_2 ((x-(6*q+5))/2) (by omega)) (by omega)
    · rcases (show x = 12*q-2 ∨ x = 12*q-1 ∨ x = 12*q ∨ x = 12*q+1 ∨ x = 12*q+2 ∨ x = 12*q+3 ∨ x = 12*q+4 by omega) with e | e | e | e | e | e | e
      · exact cst (h2_0 (q-3) (by omega)) (by omega)
      · exact cst k29_0 (by omega)
      · exact cst k20_0 (by omega)
      · exact cst k16_2 (by omega)
      · exact cst (h3_2 (q-3) (by omega)) (by omega)
      · exact cst k15_2 (by omega)
      · exact cst (h3_2 (q-4) (by omega)) (by omega)
    · rcases (show x%4 = 0 ∨ x%4 = 1 ∨ x%4 = 2 ∨ x%4 = 3 by omega) with e | e | e | e
      · exact cst (h3_2 (((14*q-4)-x)/2) (by omega)) (by omega)
      · exact cst (h4_2 (((18*q-3)-x)/2) (by omega)) (by omega)
      · exact cst (h3_2 (((14*q-4)-x)/2) (by omega)) (by omega)
      · exact cst (h4_2 (((18*q-3)-x)/2) (by omega)) (by omega)
    · rcases (show x = 14*q-3 ∨ x = 14*q-2 ∨ x = 14*q-1 ∨ x = 14*q ∨ x = 14*q+1 ∨ x = 14*q+2 ∨ x = 14*q+3 by omega) with e | e | e | e | e | e | e
      · exact cst (h4_2 (2*q) (by omega)) (by omega)
      · exact cst k8_1 (by omega)
      · exact cst (h4_2 (2*q-1) (by omega)) (by omega)
      · exact cst k23_1 (by omega)
      · exact cst (h4_2 (2*q-2) (by omega)) (by omega)
      · exact cst k19_0 (by omega)
      · exact cst (h4_2 (2*q-3) (by omega)) (by omega)
    · rcases (show x%4 = 0 ∨ x%4 = 1 ∨ x%4 = 2 ∨ x%4 = 3 by omega) with e | e | e | e
      · exact cst (h2_2 ((x-(14*q+4))/2) (by omega)) (by omega)
      · exact cst (h4_2 (((18*q-3)-x)/2) (by omega)) (by omega)
      · exact cst (h2_2 ((x-(14*q+4))/2) (by omega)) (by omega)
      · exact cst (h4_2 (((18*q-3)-x)/2) (by omega)) (by omega)
    · rcases (show x = 16*q-1 ∨ x = 16*q ∨ x = 16*q+1 ∨ x = 16*q+2 ∨ x = 16*q+3 by omega) with e | e | e | e | e
      · exact cst (h4_2 (q-1) (by omega)) (by omega)
      · exact cst k18_2 (by omega)
      · exact cst (h4_2 (q-2) (by omega)) (by omega)
      · exact cst k23_0 (by omega)
      · exact cst (h4_2 (q-3) (by omega)) (by omega)
    · rcases (show x%4 = 0 ∨ x%4 = 1 ∨ x%4 = 2 ∨ x%4 = 3 by omega) with e | e | e | e
      · exact cst (h0_2 (((18*q-2)-x)/2) (by omega)) (by omega)
      · exact cst (h4_2 (((18*q-3)-x)/2) (by omega)) (by omega)
      · exact cst (h0_2 (((18*q-2)-x)/2) (by omega)) (by omega)
      · exact cst (h4_2 (((18*q-3)-x)/2) (by omega)) (by omega)
    · rcases (show x = 18*q-2 ∨ x = 18*q-1 ∨ x = 18*q ∨ x = 18*q+1 ∨ x = 18*q+2 ∨ x = 18*q+3 ∨ x = 18*q+4 ∨ x = 18*q+5 ∨ x = 18*q+6 by omega) with e | e | e | e | e | e | e | e | e
      · exact cst (h0_2 (0) (by omega)) (by omega)
      · exact cst k31_0 (by omega)
      · exact cst k22_2 (by omega)
      · exact cst k27_0 (by omega)
      · exact cst k23_2 (by omega)
      · exact cst k33_0 (by omega)
      · exact cst k16_1 (by omega)
      · exact cst k9_1 (by omega)
      · exact cst (h1_2 (0) (by omega)) (by omega)
    · rcases (show x%4 = 0 ∨ x%4 = 1 ∨ x%4 = 2 ∨ x%4 = 3 by omega) with e | e | e | e
      · exact cst (h1_2 ((x-(18*q+6))/2) (by omega)) (by omega)
      · exact cst (h5_2 ((x-(18*q+7))/2) (by omega)) (by omega)
      · exact cst (h1_2 ((x-(18*q+6))/2) (by omega)) (by omega)
      · exact cst (h5_2 ((x-(18*q+7))/2) (by omega)) (by omega)
    · rcases (show x = 20*q+1 ∨ x = 20*q+2 ∨ x = 20*q+3 ∨ x = 20*q+4 ∨ x = 20*q+5 ∨ x = 20*q+6 ∨ x = 20*q+7 by omega) with e | e | e | e | e | e | e
      · exact cst (h5_2 (q-3) (by omega)) (by omega)
      · exact cst k22_0 (by omega)
      · exact cst (h5_2 (q-2) (by omega)) (by omega)
      · exact cst k17_1 (by omega)
      · exact cst (h5_2 (q-1) (by omega)) (by omega)
      · exact cst (h1_0 (q-3) (by omega)) (by omega)
      · exact cst (h5_2 (q) (by omega)) (by omega)
    · rcases (show x%4 = 0 ∨ x%4 = 1 ∨ x%4 = 2 ∨ x%4 = 3 by omega) with e | e | e | e
      · exact cst (h2_1 (((24*q-4)-x)/4) (by omega)) (by omega)
      · exact cst (h5_2 ((x-(18*q+7))/2) (by omega)) (by omega)
      · exact cst (h1_0 (((24*q-6)-x)/4) (by omega)) (by omega)
      · exact cst (h5_2 ((x-(18*q+7))/2) (by omega)) (by omega)
    · rcases (show x = 24*q-5 ∨ x = 24*q-4 ∨ x = 24*q-3 ∨ x = 24*q-2 ∨ x = 24*q-1 ∨ x = 24*q by omega) with e | e | e | e | e | e
      · exact cst (h5_2 (3*q-6) (by omega)) (by omega)
      · exact cst (h2_1 (0) (by omega)) (by omega)
      · exact cst (h5_2 (3*q-5) (by omega)) (by omega)
      · exact cst k17_2 (by omega)
      · exact cst (h5_2 (3*q-4) (by omega)) (by omega)
      · exact cst k21_1 (by omega)
  · rcases (show x = 24*q+2 ∨ x = 24*q+3 ∨ x = 24*q+4 ∨ x = 24*q+5 ∨ x = 24*q+6 by omega) with e | e | e | e | e
    · exact cst k24_1 (by omega)
    · exact cst k26_1 (by omega)
    · exact cst k28_1 (by omega)
    · exact cst k30_1 (by omega)
    · exact cst k32_1 (by omega)

lemma facts1 (q : ℕ) (hq : 5 ≤ q) (x : ℕ) (hx : dom (24*q+2) x) : FF (24*q+2) (ph q) (D q) 1 x :=
  cov1 q hq (fun x => FF (24*q+2) (ph q) (D q) 1 x)
    (fun j hj => (f0 q (by omega) j hj).1)
    (fun j hj => (f0 q (by omega) j hj).2.1)
    (fun j hj => (f0 q (by omega) j hj).2.2)
    (fun j hj => (f1 q (by omega) j hj).1)
    (fun j hj => (f1 q (by omega) j hj).2.1)
    (fun j hj => (f1 q (by omega) j hj).2.2)
    (fun j hj => (f2 q (by omega) j hj).1)
    (fun j hj => (f2 q (by omega) j hj).2.1)
    (fun j hj => (f2 q (by omega) j hj).2.2)
    (fun j hj => (f3 q (by omega) j hj).1)
    (fun j hj => (f3 q (by omega) j hj).2.1)
    (fun j hj => (f3 q (by omega) j hj).2.2)
    (fun j hj => (f4 q (by omega) j hj).2.2)
    (fun j hj => (f5 q (by omega) j hj).2.2)
    (fun j hj => (f6 q (by omega) j hj).2.2)
    (fun j hj => (f7 q (by omega) j hj).2.2)
    (f8 q (by omega)).1
    (f8 q (by omega)).2.1
    (f8 q (by omega)).2.2
    (f9 q (by omega)).2.1
    (f11 q (by omega)).2.2
    (f13 q (by omega)).2.1
    (f15 q (by omega)).2.1
    (f15 q (by omega)).2.2
    (f16 q (by omega)).2.1
    (f16 q (by omega)).2.2
    (f17 q (by omega)).1
    (f17 q (by omega)).2.1
    (f17 q (by omega)).2.2
    (f18 q (by omega)).1
    (f18 q (by omega)).2.1
    (f18 q (by omega)).2.2
    (f19 q (by omega)).1
    (f19 q (by omega)).2.1
    (f19 q (by omega)).2.2
    (f20 q (by omega)).1
    (f20 q (by omega)).2.1
    (f20 q (by omega)).2.2
    (f21 q (by omega)).2.1
    (f21 q (by omega)).2.2
    (f22 q (by omega)).1
    (f22 q (by omega)).2.1
    (f22 q (by omega)).2.2
    (f23 q (by omega)).1
    (f23 q (by omega)).2.1
    (f23 q (by omega)).2.2
    (f24 q (by omega)).2
    (f25 q (by omega)).1
    (f26 q (by omega)).2
    (f27 q (by omega)).1
    (f28 q (by omega)).2
    (f29 q (by omega)).1
    (f30 q (by omega)).2
    (f31 q (by omega)).1
    (f32 q (by omega)).2
    (f33 q (by omega)).1
    x hx

end CycSeven.A
end

section
open Equiv
namespace CycSeven.A

set_option maxHeartbeats 4000000 in
theorem conn1 (q : ℕ) (hq : 5 ≤ q) (R : ℕ → ℕ → Prop) (hR : Equivalence R)
    (st : ∀ x, dom (24*q+2) x → R x (ph q 1 x)) :
    ∀ y, dom (24*q+2) y → R 2 y := by
  have cst : ∀ {a b a' b' : ℕ}, R a b → a = a' → b = b' → R a' b' := fun h e1 e2 => e1 ▸ e2 ▸ h
  have tr : ∀ {a b c : ℕ}, R a b → R b c → R a c := fun h1 h2 => hR.trans h1 h2
  have e0_0 : ∀ j, j < q-2 → R (6 + 4*j) (6*q+4 + 2*j) := by
    intro j hj
    exact cst (st (6 + 4*j) (by unfold dom; omega)) rfl (l0 q (by omega) j hj).1
  have e0_1 : ∀ j, j < q-2 → R (6*q-2 - 2*j) (24*q-4 - 4*j) := by
    intro j hj
    exact cst (st (6*q-2 - 2*j) (by unfold dom; omega)) rfl (l0 q (by omega) j hj).2.1
  have e0_2 : ∀ j, j < q-2 → R (18*q-2 - 2*j) (18*q+4 + 2*j) := by
    intro j hj
    exact cst (st (18*q-2 - 2*j) (by unfold dom; omega)) rfl (l0 q (by omega) j hj).2.2
  have e1_0 : ∀ j, j < q-2 → R (24*q-6 - 4*j) (6*q-4 - 2*j) := by
    intro j hj
    exact cst (st (24*q-6 - 4*j) (by unfold dom; omega)) rfl (l1 q (by omega) j hj).1
  have e1_1 : ∀ j, j < q-2 → R (6*q+4 + 2*j) (8 + 4*j) := by
    intro j hj
    exact cst (st (6*q+4 + 2*j) (by unfold dom; omega)) rfl (l1 q (by omega) j hj).2.1
  have e1_2 : ∀ j, j < q-2 → R (18*q+6 + 2*j) (18*q-2 - 2*j) := by
    intro j hj
    exact cst (st (18*q+6 + 2*j) (by unfold dom; omega)) rfl (l1 q (by omega) j hj).2.2
  have e2_0 : ∀ j, j < q-2 → R (10*q+4 + 2*j) (10*q-2 - 2*j) := by
    intro j hj
    exact cst (st (10*q+4 + 2*j) (by unfold dom; omega)) rfl (l2 q (by omega) j hj).1
  have e2_1 : ∀ j, j < q-2 → R (24*q-4 - 4*j) (14*q-2 - 2*j) := by
    intro j hj
    exact cst (st (24*q-4 - 4*j) (by unfold dom; omega)) rfl (l2 q (by omega) j hj).2.1
  have e2_2 : ∀ j, j < q-2 → R (14*q+4 + 2*j) (6 + 4*j) := by
    intro j hj
    exact cst (st (14*q+4 + 2*j) (by unfold dom; omega)) rfl (l2 q (by omega) j hj).2.2
  have e3_0 : ∀ j, j < q-2 → R (8 + 4*j) (10*q+6 + 2*j) := by
    intro j hj
    exact cst (st (8 + 4*j) (by unfold dom; omega)) rfl (l3 q (by omega) j hj).1
  have e3_1 : ∀ j, j < q-2 → R (10*q-2 - 2*j) (24*q-6 - 4*j) := by
    intro j hj
    exact cst (st (10*q-2 - 2*j) (by unfold dom; omega)) rfl (l3 q (by omega) j hj).2.1
  have e3_2 : ∀ j, j < q-2 → R (14*q-4 - 2*j) (14*q+4 + 2*j) := by
    intro j hj
    exact cst (st (14*q-4 - 2*j) (by unfold dom; omega)) rfl (l3 q (by omega) j hj).2.2
  have e4_2 : ∀ j, j < 3*q-3 → R (18*q-3 - 2*j) (18*q+7 + 2*j) := by
    intro j hj
    exact cst (st (18*q-3 - 2*j) (by unfold dom; omega)) rfl (l4 q (by omega) j hj).2.2
  have e5_2 : ∀ j, j < 3*q-3 → R (18*q+7 + 2*j) (18*q-5 - 2*j) := by
    intro j hj
    exact cst (st (18*q+7 + 2*j) (by unfold dom; omega)) rfl (l5 q (by omega) j hj).2.2
  have e6_2 : ∀ j, j < 3*q-3 → R (6*q+1 - 2*j) (6*q+5 + 2*j) := by
    intro j hj
    exact cst (st (6*q+1 - 2*j) (by unfold dom; omega)) rfl (l6 q (by omega) j hj).2.2
  have e7_2 : ∀ j, j < 3*q-3 → R (6*q+5 + 2*j) (6*q-1 - 2*j) := by
    intro j hj
    exact cst (st (6*q+5 + 2*j) (by unfold dom; omega)) rfl (l7 q (by omega) j hj).2.2
  have g0_0 : ∀ j, j + 0 < q-4 → R (6 + 4*(j+0)) (6 + 4*(j+1)) := by
    intro j hj
    have w0 : R (6 + 4*(j+0)) (6*q+4 + 2*(j+0)) := cst (e0_0 (j+0) (by omega)) (by omega) (by omega)
    have w1 : R (6*q+4 + 2*(j+0)) (8 + 4*(j+0)) := cst (e1_1 (j+0) (by omega)) (by omega) (by omega)
    have w2 : R (8 + 4*(j+0)) (10*q+6 + 2*(j+0)) := cst (e3_0 (j+0) (by omega)) (by omega) (by omega)
    have w3 : R (10*q+6 + 2*(j+0)) (10*q-2 - 2*(j+1)) := cst (e2_0 (j+1) (by omega)) (by omega) (by omega)
    have w4 : R (10*q-2 - 2*(j+1)) (24*q-6 - 4*(j+1)) := cst (e3_1 (j+1) (by omega)) (by omega) (by omega)
    have w5 : R (24*q-6 - 4*(j+1)) (6*q-4 - 2*(j+1)) := cst (e1_0 (j+1) (by omega)) (by omega) (by omega)
    have w6 : R (6*q-4 - 2*(j+1)) (24*q-4 - 4*(j+2)) := cst (e0_1 (j+2) (by omega)) (by omega) (by omega)
    have w7 : R (24*q-4 - 4*(j+2)) (14*q-2 - 2*(j+2)) := cst (e2_1 (j+2) (by omega)) (by omega) (by omega)
    have w8 : R (14*q-2 - 2*(j+2)) (14*q+4 + 2*(j+1)) := cst (e3_2 (j+1) (by omega)) (by omega) (by omega)
    have w9 : R (14*q+4 + 2*(j+1)) (6 + 4*(j+1)) := cst (e2_2 (j+1) (by omega)) (by omega) (by omega)
    exact cst (tr (tr (tr (tr (tr (tr (tr (tr (tr w0 w1) w2) w3) w4) w5) w6) w7) w8) w9) rfl (by omega)
  have G0_0 : ∀ j, j + 0 ≤ q-4 → R (6 + 4*(0)) (6 + 4*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g0_0 j (by omega)
      exact tr i (cst w (by omega) (by omega))
  have g0_1 : ∀ j, j + 1 < q-3 → R (6*q-2 - 2*(j+1)) (6*q-2 - 2*(j+2)) := by
    intro j hj
    have w0 : R (6*q-2 - 2*(j+1)) (24*q-4 - 4*(j+1)) := cst (e0_1 (j+1) (by omega)) (by omega) (by omega)
    have w1 : R (24*q-4 - 4*(j+1)) (14*q-2 - 2*(j+1)) := cst (e2_1 (j+1) (by omega)) (by omega) (by omega)
    have w2 : R (14*q-2 - 2*(j+1)) (14*q+4 + 2*(j+0)) := cst (e3_2 (j+0) (by omega)) (by omega) (by omega)
    have w3 : R (14*q+4 + 2*(j+0)) (6 + 4*(j+0)) := cst (e2_2 (j+0) (by omega)) (by omega) (by omega)
    have w4 : R (6 + 4*(j+0)) (6*q+4 + 2*(j+0)) := cst (e0_0 (j+0) (by omega)) (by omega) (by omega)
    have w5 : R (6*q+4 + 2*(j+0)) (8 + 4*(j+0)) := cst (e1_1 (j+0) (by omega)) (by omega) (by omega)
    have w6 : R (8 + 4*(j+0)) (10*q+6 + 2*(j+0)) := cst (e3_0 (j+0) (by omega)) (by omega) (by omega)
    have w7 : R (10*q+6 + 2*(j+0)) (10*q-2 - 2*(j+1)) := cst (e2_0 (j+1) (by omega)) (by omega) (by omega)
    have w8 : R (10*q-2 - 2*(j+1)) (24*q-6 - 4*(j+1)) := cst (e3_1 (j+1) (by omega)) (by omega) (by omega)
    have w9 : R (24*q-6 - 4*(j+1)) (6*q-4 - 2*(j+1)) := cst (e1_0 (j+1) (by omega)) (by omega) (by omega)
    exact cst (tr (tr (tr (tr (tr (tr (tr (tr (tr w0 w1) w2) w3) w4) w5) w6) w7) w8) w9) rfl (by omega)
  have G0_1 : ∀ j, j + 1 ≤ q-3 → R (6*q-2 - 2*(1)) (6*q-2 - 2*(j+1)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g0_1 j (by omega)
      exact tr i (cst w (by omega) (by omega))
  have g0_2 : ∀ j, j + 1 < q-2 → R (18*q-2 - 2*(j+1)) (18*q-2 - 2*(j+0)) := by
    intro j hj
    have w0 : R (18*q-2 - 2*(j+1)) (18*q+4 + 2*(j+1)) := cst (e0_2 (j+1) (by omega)) (by omega) (by omega)
    have w1 : R (18*q+4 + 2*(j+1)) (18*q-2 - 2*(j+0)) := cst (e1_2 (j+0) (by omega)) (by omega) (by omega)
    exact cst (tr w0 w1) rfl (by omega)
  have G0_2 : ∀ j, j + 1 ≤ q-2 → R (18*q-2 - 2*(0)) (18*q-2 - 2*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g0_2 j (by omega)
      exact tr i (cst (hR.symm w) (by omega) (by omega))
  have g1_0 : ∀ j, j + 0 < q-3 → R (24*q-6 - 4*(j+0)) (24*q-6 - 4*(j+1)) := by
    intro j hj
    have w0 : R (24*q-6 - 4*(j+0)) (6*q-4 - 2*(j+0)) := cst (e1_0 (j+0) (by omega)) (by omega) (by omega)
    have w1 : R (6*q-4 - 2*(j+0)) (24*q-4 - 4*(j+1)) := cst (e0_1 (j+1) (by omega)) (by omega) (by omega)
    have w2 : R (24*q-4 - 4*(j+1)) (14*q-2 - 2*(j+1)) := cst (e2_1 (j+1) (by omega)) (by omega) (by omega)
    have w3 : R (14*q-2 - 2*(j+1)) (14*q+4 + 2*(j+0)) := cst (e3_2 (j+0) (by omega)) (by omega) (by omega)
    have w4 : R (14*q+4 + 2*(j+0)) (6 + 4*(j+0)) := cst (e2_2 (j+0) (by omega)) (by omega) (by omega)
    have w5 : R (6 + 4*(j+0)) (6*q+4 + 2*(j+0)) := cst (e0_0 (j+0) (by omega)) (by omega) (by omega)
    have w6 : R (6*q+4 + 2*(j+0)) (8 + 4*(j+0)) := cst (e1_1 (j+0) (by omega)) (by omega) (by omega)
    have w7 : R (8 + 4*(j+0)) (10*q+6 + 2*(j+0)) := cst (e3_0 (j+0) (by omega)) (by omega) (by omega)
    have w8 : R (10*q+6 + 2*(j+0)) (10*q-2 - 2*(j+1)) := cst (e2_0 (j+1) (by omega)) (by omega) (by omega)
    have w9 : R (10*q-2 - 2*(j+1)) (24*q-6 - 4*(j+1)) := cst (e3_1 (j+1) (by omega)) (by omega) (by omega)
    exact cst (tr (tr (tr (tr (tr (tr (tr (tr (tr w0 w1) w2) w3) w4) w5) w6) w7) w8) w9) rfl (by omega)
  have G1_0 : ∀ j, j + 0 ≤ q-3 → R (24*q-6 - 4*(0)) (24*q-6 - 4*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g1_0 j (by omega)
      exact tr i (cst w (by omega) (by omega))
  have g1_1 : ∀ j, j + 0 < q-4 → R (6*q+4 + 2*(j+0)) (6*q+4 + 2*(j+1)) := by
    intro j hj
    have w0 : R (6*q+4 + 2*(j+0)) (8 + 4*(j+0)) := cst (e1_1 (j+0) (by omega)) (by omega) (by omega)
    have w1 : R (8 + 4*(j+0)) (10*q+6 + 2*(j+0)) := cst (e3_0 (j+0) (by omega)) (by omega) (by omega)
    have w2 : R (10*q+6 + 2*(j+0)) (10*q-2 - 2*(j+1)) := cst (e2_0 (j+1) (by omega)) (by omega) (by omega)
    have w3 : R (10*q-2 - 2*(j+1)) (24*q-6 - 4*(j+1)) := cst (e3_1 (j+1) (by omega)) (by omega) (by omega)
    have w4 : R (24*q-6 - 4*(j+1)) (6*q-4 - 2*(j+1)) := cst (e1_0 (j+1) (by omega)) (by omega) (by omega)
    have w5 : R (6*q-4 - 2*(j+1)) (24*q-4 - 4*(j+2)) := cst (e0_1 (j+2) (by omega)) (by omega) (by omega)
    have w6 : R (24*q-4 - 4*(j+2)) (14*q-2 - 2*(j+2)) := cst (e2_1 (j+2) (by omega)) (by omega) (by omega)
    have w7 : R (14*q-2 - 2*(j+2)) (14*q+4 + 2*(j+1)) := cst (e3_2 (j+1) (by omega)) (by omega) (by omega)
    have w8 : R (14*q+4 + 2*(j+1)) (6 + 4*(j+1)) := cst (e2_2 (j+1) (by omega)) (by omega) (by omega)
    have w9 : R (6 + 4*(j+1)) (6*q+4 + 2*(j+1)) := cst (e0_0 (j+1) (by omega)) (by omega) (by omega)
    exact cst (tr (tr (tr (tr (tr (tr (tr (tr (tr w0 w1) w2) w3) w4) w5) w6) w7) w8) w9) rfl (by omega)
  have G1_1 : ∀ j, j + 0 ≤ q-4 → R (6*q+4 + 2*(0)) (6*q+4 + 2*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g1_1 j (by omega)
      exact tr i (cst w (by omega) (by omega))
  have g1_2 : ∀ j, j + 1 < q-2 → R (18*q+6 + 2*(j+1)) (18*q+6 + 2*(j+0)) := by
    intro j hj
    have w0 : R (18*q+6 + 2*(j+1)) (18*q-2 - 2*(j+1)) := cst (e1_2 (j+1) (by omega)) (by omega) (by omega)
    have w1 : R (18*q-2 - 2*(j+1)) (18*q+4 + 2*(j+1)) := cst (e0_2 (j+1) (by omega)) (by omega) (by omega)
    exact cst (tr w0 w1) rfl (by omega)
  have G1_2 : ∀ j, j + 1 ≤ q-2 → R (18*q+6 + 2*(0)) (18*q+6 + 2*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g1_2 j (by omega)
      exact tr i (cst (hR.symm w) (by omega) (by omega))
  have g2_0 : ∀ j, j + 0 < q-3 → R (10*q+4 + 2*(j+0)) (10*q+4 + 2*(j+1)) := by
    intro j hj
    have w0 : R (10*q+4 + 2*(j+0)) (10*q-2 - 2*(j+0)) := cst (e2_0 (j+0) (by omega)) (by omega) (by omega)
    have w1 : R (10*q-2 - 2*(j+0)) (24*q-6 - 4*(j+0)) := cst (e3_1 (j+0) (by omega)) (by omega) (by omega)
    have w2 : R (24*q-6 - 4*(j+0)) (6*q-4 - 2*(j+0)) := cst (e1_0 (j+0) (by omega)) (by omega) (by omega)
    have w3 : R (6*q-4 - 2*(j+0)) (24*q-4 - 4*(j+1)) := cst (e0_1 (j+1) (by omega)) (by omega) (by omega)
    have w4 : R (24*q-4 - 4*(j+1)) (14*q-2 - 2*(j+1)) := cst (e2_1 (j+1) (by omega)) (by omega) (by omega)
    have w5 : R (14*q-2 - 2*(j+1)) (14*q+4 + 2*(j+0)) := cst (e3_2 (j+0) (by omega)) (by omega) (by omega)
    have w6 : R (14*q+4 + 2*(j+0)) (6 + 4*(j+0)) := cst (e2_2 (j+0) (by omega)) (by omega) (by omega)
    have w7 : R (6 + 4*(j+0)) (6*q+4 + 2*(j+0)) := cst (e0_0 (j+0) (by omega)) (by omega) (by omega)
    have w8 : R (6*q+4 + 2*(j+0)) (8 + 4*(j+0)) := cst (e1_1 (j+0) (by omega)) (by omega) (by omega)
    have w9 : R (8 + 4*(j+0)) (10*q+6 + 2*(j+0)) := cst (e3_0 (j+0) (by omega)) (by omega) (by omega)
    exact cst (tr (tr (tr (tr (tr (tr (tr (tr (tr w0 w1) w2) w3) w4) w5) w6) w7) w8) w9) rfl (by omega)
  have G2_0 : ∀ j, j + 0 ≤ q-3 → R (10*q+4 + 2*(0)) (10*q+4 + 2*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g2_0 j (by omega)
      exact tr i (cst w (by omega) (by omega))
  have g2_1 : ∀ j, j + 1 < q-3 → R (24*q-4 - 4*(j+1)) (24*q-4 - 4*(j+2)) := by
    intro j hj
    have w0 : R (24*q-4 - 4*(j+1)) (14*q-2 - 2*(j+1)) := cst (e2_1 (j+1) (by omega)) (by omega) (by omega)
    have w1 : R (14*q-2 - 2*(j+1)) (14*q+4 + 2*(j+0)) := cst (e3_2 (j+0) (by omega)) (by omega) (by omega)
    have w2 : R (14*q+4 + 2*(j+0)) (6 + 4*(j+0)) := cst (e2_2 (j+0) (by omega)) (by omega) (by omega)
    have w3 : R (6 + 4*(j+0)) (6*q+4 + 2*(j+0)) := cst (e0_0 (j+0) (by omega)) (by omega) (by omega)
    have w4 : R (6*q+4 + 2*(j+0)) (8 + 4*(j+0)) := cst (e1_1 (j+0) (by omega)) (by omega) (by omega)
    have w5 : R (8 + 4*(j+0)) (10*q+6 + 2*(j+0)) := cst (e3_0 (j+0) (by omega)) (by omega) (by omega)
    have w6 : R (10*q+6 + 2*(j+0)) (10*q-2 - 2*(j+1)) := cst (e2_0 (j+1) (by omega)) (by omega) (by omega)
    have w7 : R (10*q-2 - 2*(j+1)) (24*q-6 - 4*(j+1)) := cst (e3_1 (j+1) (by omega)) (by omega) (by omega)
    have w8 : R (24*q-6 - 4*(j+1)) (6*q-4 - 2*(j+1)) := cst (e1_0 (j+1) (by omega)) (by omega) (by omega)
    have w9 : R (6*q-4 - 2*(j+1)) (24*q-4 - 4*(j+2)) := cst (e0_1 (j+2) (by omega)) (by omega) (by omega)
    exact cst (tr (tr (tr (tr (tr (tr (tr (tr (tr w0 w1) w2) w3) w4) w5) w6) w7) w8) w9) rfl (by omega)
  have G2_1 : ∀ j, j + 1 ≤ q-3 → R (24*q-4 - 4*(1)) (24*q-4 - 4*(j+1)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g2_1 j (by omega)
      exact tr i (cst w (by omega) (by omega))
  have g2_2 : ∀ j, j + 0 < q-4 → R (14*q+4 + 2*(j+0)) (14*q+4 + 2*(j+1)) := by
    intro j hj
    have w0 : R (14*q+4 + 2*(j+0)) (6 + 4*(j+0)) := cst (e2_2 (j+0) (by omega)) (by omega) (by omega)
    have w1 : R (6 + 4*(j+0)) (6*q+4 + 2*(j+0)) := cst (e0_0 (j+0) (by omega)) (by omega) (by omega)
    have w2 : R (6*q+4 + 2*(j+0)) (8 + 4*(j+0)) := cst (e1_1 (j+0) (by omega)) (by omega) (by omega)
    have w3 : R (8 + 4*(j+0)) (10*q+6 + 2*(j+0)) := cst (e3_0 (j+0) (by omega)) (by omega) (by omega)
    have w4 : R (10*q+6 + 2*(j+0)) (10*q-2 - 2*(j+1)) := cst (e2_0 (j+1) (by omega)) (by omega) (by omega)
    have w5 : R (10*q-2 - 2*(j+1)) (24*q-6 - 4*(j+1)) := cst (e3_1 (j+1) (by omega)) (by omega) (by omega)
    have w6 : R (24*q-6 - 4*(j+1)) (6*q-4 - 2*(j+1)) := cst (e1_0 (j+1) (by omega)) (by omega) (by omega)
    have w7 : R (6*q-4 - 2*(j+1)) (24*q-4 - 4*(j+2)) := cst (e0_1 (j+2) (by omega)) (by omega) (by omega)
    have w8 : R (24*q-4 - 4*(j+2)) (14*q-2 - 2*(j+2)) := cst (e2_1 (j+2) (by omega)) (by omega) (by omega)
    have w9 : R (14*q-2 - 2*(j+2)) (14*q+4 + 2*(j+1)) := cst (e3_2 (j+1) (by omega)) (by omega) (by omega)
    exact cst (tr (tr (tr (tr (tr (tr (tr (tr (tr w0 w1) w2) w3) w4) w5) w6) w7) w8) w9) rfl (by omega)
  have G2_2 : ∀ j, j + 0 ≤ q-4 → R (14*q+4 + 2*(0)) (14*q+4 + 2*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g2_2 j (by omega)
      exact tr i (cst w (by omega) (by omega))
  have g3_0 : ∀ j, j + 0 < q-4 → R (8 + 4*(j+0)) (8 + 4*(j+1)) := by
    intro j hj
    have w0 : R (8 + 4*(j+0)) (10*q+6 + 2*(j+0)) := cst (e3_0 (j+0) (by omega)) (by omega) (by omega)
    have w1 : R (10*q+6 + 2*(j+0)) (10*q-2 - 2*(j+1)) := cst (e2_0 (j+1) (by omega)) (by omega) (by omega)
    have w2 : R (10*q-2 - 2*(j+1)) (24*q-6 - 4*(j+1)) := cst (e3_1 (j+1) (by omega)) (by omega) (by omega)
    have w3 : R (24*q-6 - 4*(j+1)) (6*q-4 - 2*(j+1)) := cst (e1_0 (j+1) (by omega)) (by omega) (by omega)
    have w4 : R (6*q-4 - 2*(j+1)) (24*q-4 - 4*(j+2)) := cst (e0_1 (j+2) (by omega)) (by omega) (by omega)
    have w5 : R (24*q-4 - 4*(j+2)) (14*q-2 - 2*(j+2)) := cst (e2_1 (j+2) (by omega)) (by omega) (by omega)
    have w6 : R (14*q-2 - 2*(j+2)) (14*q+4 + 2*(j+1)) := cst (e3_2 (j+1) (by omega)) (by omega) (by omega)
    have w7 : R (14*q+4 + 2*(j+1)) (6 + 4*(j+1)) := cst (e2_2 (j+1) (by omega)) (by omega) (by omega)
    have w8 : R (6 + 4*(j+1)) (6*q+4 + 2*(j+1)) := cst (e0_0 (j+1) (by omega)) (by omega) (by omega)
    have w9 : R (6*q+4 + 2*(j+1)) (8 + 4*(j+1)) := cst (e1_1 (j+1) (by omega)) (by omega) (by omega)
    exact cst (tr (tr (tr (tr (tr (tr (tr (tr (tr w0 w1) w2) w3) w4) w5) w6) w7) w8) w9) rfl (by omega)
  have G3_0 : ∀ j, j + 0 ≤ q-4 → R (8 + 4*(0)) (8 + 4*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g3_0 j (by omega)
      exact tr i (cst w (by omega) (by omega))
  have g3_1 : ∀ j, j + 0 < q-3 → R (10*q-2 - 2*(j+0)) (10*q-2 - 2*(j+1)) := by
    intro j hj
    have w0 : R (10*q-2 - 2*(j+0)) (24*q-6 - 4*(j+0)) := cst (e3_1 (j+0) (by omega)) (by omega) (by omega)
    have w1 : R (24*q-6 - 4*(j+0)) (6*q-4 - 2*(j+0)) := cst (e1_0 (j+0) (by omega)) (by omega) (by omega)
    have w2 : R (6*q-4 - 2*(j+0)) (24*q-4 - 4*(j+1)) := cst (e0_1 (j+1) (by omega)) (by omega) (by omega)
    have w3 : R (24*q-4 - 4*(j+1)) (14*q-2 - 2*(j+1)) := cst (e2_1 (j+1) (by omega)) (by omega) (by omega)
    have w4 : R (14*q-2 - 2*(j+1)) (14*q+4 + 2*(j+0)) := cst (e3_2 (j+0) (by omega)) (by omega) (by omega)
    have w5 : R (14*q+4 + 2*(j+0)) (6 + 4*(j+0)) := cst (e2_2 (j+0) (by omega)) (by omega) (by omega)
    have w6 : R (6 + 4*(j+0)) (6*q+4 + 2*(j+0)) := cst (e0_0 (j+0) (by omega)) (by omega) (by omega)
    have w7 : R (6*q+4 + 2*(j+0)) (8 + 4*(j+0)) := cst (e1_1 (j+0) (by omega)) (by omega) (by omega)
    have w8 : R (8 + 4*(j+0)) (10*q+6 + 2*(j+0)) := cst (e3_0 (j+0) (by omega)) (by omega) (by omega)
    have w9 : R (10*q+6 + 2*(j+0)) (10*q-2 - 2*(j+1)) := cst (e2_0 (j+1) (by omega)) (by omega) (by omega)
    exact cst (tr (tr (tr (tr (tr (tr (tr (tr (tr w0 w1) w2) w3) w4) w5) w6) w7) w8) w9) rfl (by omega)
  have G3_1 : ∀ j, j + 0 ≤ q-3 → R (10*q-2 - 2*(0)) (10*q-2 - 2*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g3_1 j (by omega)
      exact tr i (cst w (by omega) (by omega))
  have g3_2 : ∀ j, j + 0 < q-4 → R (14*q-4 - 2*(j+0)) (14*q-4 - 2*(j+1)) := by
    intro j hj
    have w0 : R (14*q-4 - 2*(j+0)) (14*q+4 + 2*(j+0)) := cst (e3_2 (j+0) (by omega)) (by omega) (by omega)
    have w1 : R (14*q+4 + 2*(j+0)) (6 + 4*(j+0)) := cst (e2_2 (j+0) (by omega)) (by omega) (by omega)
    have w2 : R (6 + 4*(j+0)) (6*q+4 + 2*(j+0)) := cst (e0_0 (j+0) (by omega)) (by omega) (by omega)
    have w3 : R (6*q+4 + 2*(j+0)) (8 + 4*(j+0)) := cst (e1_1 (j+0) (by omega)) (by omega) (by omega)
    have w4 : R (8 + 4*(j+0)) (10*q+6 + 2*(j+0)) := cst (e3_0 (j+0) (by omega)) (by omega) (by omega)
    have w5 : R (10*q+6 + 2*(j+0)) (10*q-2 - 2*(j+1)) := cst (e2_0 (j+1) (by omega)) (by omega) (by omega)
    have w6 : R (10*q-2 - 2*(j+1)) (24*q-6 - 4*(j+1)) := cst (e3_1 (j+1) (by omega)) (by omega) (by omega)
    have w7 : R (24*q-6 - 4*(j+1)) (6*q-4 - 2*(j+1)) := cst (e1_0 (j+1) (by omega)) (by omega) (by omega)
    have w8 : R (6*q-4 - 2*(j+1)) (24*q-4 - 4*(j+2)) := cst (e0_1 (j+2) (by omega)) (by omega) (by omega)
    have w9 : R (24*q-4 - 4*(j+2)) (14*q-2 - 2*(j+2)) := cst (e2_1 (j+2) (by omega)) (by omega) (by omega)
    exact cst (tr (tr (tr (tr (tr (tr (tr (tr (tr w0 w1) w2) w3) w4) w5) w6) w7) w8) w9) rfl (by omega)
  have G3_2 : ∀ j, j + 0 ≤ q-4 → R (14*q-4 - 2*(0)) (14*q-4 - 2*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g3_2 j (by omega)
      exact tr i (cst w (by omega) (by omega))
  have g4_2 : ∀ j, j + 0 < 3*q-4 → R (18*q-3 - 2*(j+0)) (18*q-3 - 2*(j+1)) := by
    intro j hj
    have w0 : R (18*q-3 - 2*(j+0)) (18*q+7 + 2*(j+0)) := cst (e4_2 (j+0) (by omega)) (by omega) (by omega)
    have w1 : R (18*q+7 + 2*(j+0)) (18*q-5 - 2*(j+0)) := cst (e5_2 (j+0) (by omega)) (by omega) (by omega)
    exact cst (tr w0 w1) rfl (by omega)
  have G4_2 : ∀ j, j + 0 ≤ 3*q-4 → R (18*q-3 - 2*(0)) (18*q-3 - 2*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g4_2 j (by omega)
      exact tr i (cst w (by omega) (by omega))
  have g5_2 : ∀ j, j + 0 < 3*q-4 → R (18*q+7 + 2*(j+0)) (18*q+7 + 2*(j+1)) := by
    intro j hj
    have w0 : R (18*q+7 + 2*(j+0)) (18*q-5 - 2*(j+0)) := cst (e5_2 (j+0) (by omega)) (by omega) (by omega)
    have w1 : R (18*q-5 - 2*(j+0)) (18*q+7 + 2*(j+1)) := cst (e4_2 (j+1) (by omega)) (by omega) (by omega)
    exact cst (tr w0 w1) rfl (by omega)
  have G5_2 : ∀ j, j + 0 ≤ 3*q-4 → R (18*q+7 + 2*(0)) (18*q+7 + 2*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g5_2 j (by omega)
      exact tr i (cst w (by omega) (by omega))
  have g6_2 : ∀ j, j + 0 < 3*q-4 → R (6*q+1 - 2*(j+0)) (6*q+1 - 2*(j+1)) := by
    intro j hj
    have w0 : R (6*q+1 - 2*(j+0)) (6*q+5 + 2*(j+0)) := cst (e6_2 (j+0) (by omega)) (by omega) (by omega)
    have w1 : R (6*q+5 + 2*(j+0)) (6*q-1 - 2*(j+0)) := cst (e7_2 (j+0) (by omega)) (by omega) (by omega)
    exact cst (tr w0 w1) rfl (by omega)
  have G6_2 : ∀ j, j + 0 ≤ 3*q-4 → R (6*q+1 - 2*(0)) (6*q+1 - 2*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g6_2 j (by omega)
      exact tr i (cst w (by omega) (by omega))
  have g7_2 : ∀ j, j + 0 < 3*q-4 → R (6*q+5 + 2*(j+0)) (6*q+5 + 2*(j+1)) := by
    intro j hj
    have w0 : R (6*q+5 + 2*(j+0)) (6*q-1 - 2*(j+0)) := cst (e7_2 (j+0) (by omega)) (by omega) (by omega)
    have w1 : R (6*q-1 - 2*(j+0)) (6*q+5 + 2*(j+1)) := cst (e6_2 (j+1) (by omega)) (by omega) (by omega)
    exact cst (tr w0 w1) rfl (by omega)
  have G7_2 : ∀ j, j + 0 ≤ 3*q-4 → R (6*q+5 + 2*(0)) (6*q+5 + 2*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g7_2 j (by omega)
      exact tr i (cst w (by omega) (by omega))
  have n0 : R 2 (2) := hR.refl _
  have n1 : R 2 (16*q+2) := tr n0 (cst (st (2) (by unfold dom; omega)) rfl (l18 q (by omega)).2.1 : R (2) (16*q+2))
  have n2 : R 2 (5) := tr n0 (hR.symm (cst (st (5) (by unfold dom; omega)) rfl (l21 q (by omega)).2.2 : R (5) (2)))
  have n3 : R 2 (6*q) := tr n1 (cst (st (16*q+2) (by unfold dom; omega)) rfl (l23 q (by omega)).1 : R (16*q+2) (6*q))
  have n4 : R 2 (7) := tr n2 (hR.symm (cst (st (7) (by unfold dom; omega)) rfl (l13 q (by omega)).2.1 : R (7) (5)))
  have n5 : R 2 (18*q+3) := tr n3 (cst (st (6*q) (by unfold dom; omega)) rfl (l15 q (by omega)).2.1 : R (6*q) (18*q+3))
  have n6 : R 2 (12*q-3) := tr n4 (hR.symm (cst (e7_2 (3*q-4) (by omega)) (by omega) (by omega) : R (12*q-3) (7)))
  have n7 : R 2 (24*q+6) := tr n5 (cst (st (18*q+3) (by unfold dom; omega)) rfl (l33 q (by omega)).1 : R (18*q+3) (24*q+6))
  have n8 : R 2 (6*q+5) := tr n6 (hR.symm (cst (G7_2 (3*q-4) (by omega)) (by omega) (by omega) : R (6*q+5) (12*q-3)))
  have n9 : R 2 (18*q+5) := tr n7 (cst (st (24*q+6) (by unfold dom; omega)) rfl (l32 q (by omega)).2 : R (24*q+6) (18*q+5))
  have n10 : R 2 (6*q+1) := tr n8 (hR.symm (cst (e6_2 (0) (by omega)) (by omega) (by omega) : R (6*q+1) (6*q+5)))
  have n11 : R 2 (18*q-3) := tr n9 (cst (st (18*q+5) (by unfold dom; omega)) rfl (l9 q (by omega)).2.1 : R (18*q+5) (18*q-3))
  have n12 : R 2 (24*q+5) := tr n10 (hR.symm (cst (st (24*q+5) (by unfold dom; omega)) rfl (l30 q (by omega)).2 : R (24*q+5) (6*q+1)))
  have n13 : R 2 (12*q+5) := tr n11 (cst (G4_2 (3*q-4) (by omega)) (by omega) (by omega) : R (18*q-3) (12*q+5))
  have n14 : R 2 (18*q+7) := tr n11 (cst (e4_2 (0) (by omega)) (by omega) (by omega) : R (18*q-3) (18*q+7))
  have n15 : R 2 (18*q-1) := tr n12 (hR.symm (cst (st (18*q-1) (by unfold dom; omega)) rfl (l31 q (by omega)).1 : R (18*q-1) (24*q+5)))
  have n16 : R 2 (24*q-1) := tr n13 (cst (e4_2 (3*q-4) (by omega)) (by omega) (by omega) : R (12*q+5) (24*q-1))
  have n17 : R 2 (24*q+4) := tr n15 (hR.symm (cst (st (24*q+4) (by unfold dom; omega)) rfl (l28 q (by omega)).2 : R (24*q+4) (18*q-1)))
  have n18 : R 2 (12*q+3) := tr n16 (cst (e5_2 (3*q-4) (by omega)) (by omega) (by omega) : R (24*q-1) (12*q+3))
  have n19 : R 2 (12*q-1) := tr n17 (hR.symm (cst (st (12*q-1) (by unfold dom; omega)) rfl (l29 q (by omega)).1 : R (12*q-1) (24*q+4)))
  have n20 : R 2 (18*q+2) := tr n18 (cst (st (12*q+3) (by unfold dom; omega)) rfl (l15 q (by omega)).2.2 : R (12*q+3) (18*q+2))
  have n21 : R 2 (24*q+3) := tr n19 (hR.symm (cst (st (24*q+3) (by unfold dom; omega)) rfl (l26 q (by omega)).2 : R (24*q+3) (12*q-1)))
  have n22 : R 2 (10*q+2) := tr n20 (cst (st (18*q+2) (by unfold dom; omega)) rfl (l23 q (by omega)).2.2 : R (18*q+2) (10*q+2))
  have n23 : R 2 (18*q+1) := tr n21 (hR.symm (cst (st (18*q+1) (by unfold dom; omega)) rfl (l27 q (by omega)).1 : R (18*q+1) (24*q+3)))
  have n24 : R 2 (4*q) := tr n22 (cst (st (10*q+2) (by unfold dom; omega)) rfl (l22 q (by omega)).2.1 : R (10*q+2) (4*q))
  have n25 : R 2 (24*q+2) := tr n23 (hR.symm (cst (st (24*q+2) (by unfold dom; omega)) rfl (l24 q (by omega)).2 : R (24*q+2) (18*q+1)))
  have n26 : R 2 (12*q+2) := tr n24 (cst (st (4*q) (by unfold dom; omega)) rfl (l20 q (by omega)).2.1 : R (4*q) (12*q+2))
  have n27 : R 2 (6*q+3) := tr n25 (hR.symm (cst (st (6*q+3) (by unfold dom; omega)) rfl (l25 q (by omega)).1 : R (6*q+3) (24*q+2)))
  have n28 : R 2 (16*q-2) := tr n26 (cst (e3_2 (q-3) (by omega)) (by omega) (by omega) : R (12*q+2) (16*q-2))
  have n29 : R 2 (18*q+4) := tr n27 (hR.symm (cst (st (18*q+4) (by unfold dom; omega)) rfl (l16 q (by omega)).2.1 : R (18*q+4) (6*q+3)))
  have n30 : R 2 (4*q-6) := tr n28 (cst (e2_2 (q-3) (by omega)) (by omega) (by omega) : R (16*q-2) (4*q-6))
  have n31 : R 2 (18*q-2) := tr n29 (hR.symm (cst (e0_2 (0) (by omega)) (by omega) (by omega) : R (18*q-2) (18*q+4)))
  have n32 : R 2 (8*q-2) := tr n30 (cst (e0_0 (q-3) (by omega)) (by omega) (by omega) : R (4*q-6) (8*q-2))
  have n33 : R 2 (16*q+4) := tr n31 (cst (G0_2 (q-3) (by omega)) (by omega) (by omega) : R (18*q-2) (16*q+4))
  have n34 : R 2 (18*q+6) := tr n31 (hR.symm (cst (e1_2 (0) (by omega)) (by omega) (by omega) : R (18*q+6) (18*q-2)))
  have n35 : R 2 (4*q-4) := tr n32 (cst (e1_1 (q-3) (by omega)) (by omega) (by omega) : R (8*q-2) (4*q-4))
  have n36 : R 2 (20*q) := tr n33 (hR.symm (cst (e1_2 (q-3) (by omega)) (by omega) (by omega) : R (20*q) (16*q+4)))
  have n37 : R 2 (12*q) := tr n35 (cst (e3_0 (q-3) (by omega)) (by omega) (by omega) : R (4*q-4) (12*q))
  have n38 : R 2 (20*q+4) := tr n36 (hR.symm (cst (st (20*q+4) (by unfold dom; omega)) rfl (l17 q (by omega)).2.1 : R (20*q+4) (20*q)))
  have n39 : R 2 (16*q) := tr n37 (cst (st (12*q) (by unfold dom; omega)) rfl (l20 q (by omega)).1 : R (12*q) (16*q))
  have n40 : R 2 (6*q+2) := tr n38 (hR.symm (cst (st (6*q+2) (by unfold dom; omega)) rfl (l19 q (by omega)).2.2 : R (6*q+2) (20*q+4)))
  have n41 : R 2 (24*q) := tr n39 (cst (st (16*q) (by unfold dom; omega)) rfl (l18 q (by omega)).2.2 : R (16*q) (24*q))
  have n42 : R 2 (20*q+2) := tr n40 (hR.symm (cst (st (20*q+2) (by unfold dom; omega)) rfl (l22 q (by omega)).1 : R (20*q+2) (6*q+2)))
  have n43 : R 2 (3) := tr n41 (cst (st (24*q) (by unfold dom; omega)) rfl (l21 q (by omega)).2.1 : R (24*q) (3))
  have n44 : R 2 (8*q+2) := tr n42 (hR.symm (cst (st (8*q+2) (by unfold dom; omega)) rfl (l20 q (by omega)).2.2 : R (8*q+2) (20*q+2)))
  have n45 : R 2 (12*q+1) := tr n43 (cst (st (3) (by unfold dom; omega)) rfl (l11 q (by omega)).2.2 : R (3) (12*q+1))
  have n46 : R 2 (8*q) := tr n44 (hR.symm (cst (st (8*q) (by unfold dom; omega)) rfl (l18 q (by omega)).1 : R (8*q) (8*q+2)))
  have n47 : R 2 (6*q-2) := tr n45 (cst (st (12*q+1) (by unfold dom; omega)) rfl (l16 q (by omega)).2.2 : R (12*q+1) (6*q-2))
  have n48 : R 2 (14*q) := tr n46 (hR.symm (cst (st (14*q) (by unfold dom; omega)) rfl (l23 q (by omega)).2.1 : R (14*q) (8*q)))
  have n49 : R 2 (24*q-4) := tr n47 (cst (e0_1 (0) (by omega)) (by omega) (by omega) : R (6*q-2) (24*q-4))
  have n50 : R 2 (18*q) := tr n48 (hR.symm (cst (st (18*q) (by unfold dom; omega)) rfl (l22 q (by omega)).2.2 : R (18*q) (14*q)))
  have n51 : R 2 (14*q-2) := tr n49 (cst (e2_1 (0) (by omega)) (by omega) (by omega) : R (24*q-4) (14*q-2))
  have n52 : R 2 (14*q+2) := tr n50 (hR.symm (cst (st (14*q+2) (by unfold dom; omega)) rfl (l19 q (by omega)).1 : R (14*q+2) (18*q)))
  have n53 : R 2 (24*q-2) := tr n51 (cst (st (14*q-2) (by unfold dom; omega)) rfl (l8 q (by omega)).2.1 : R (14*q-2) (24*q-2))
  have n54 : R 2 (4) := tr n52 (hR.symm (cst (st (4) (by unfold dom; omega)) rfl (l8 q (by omega)).1 : R (4) (14*q+2)))
  have n55 : R 2 (4*q-2) := tr n53 (cst (st (24*q-2) (by unfold dom; omega)) rfl (l17 q (by omega)).2.2 : R (24*q-2) (4*q-2))
  have n56 : R 2 (4*q+2) := tr n54 (hR.symm (cst (st (4*q+2) (by unfold dom; omega)) rfl (l17 q (by omega)).1 : R (4*q+2) (4)))
  have n57 : R 2 (10*q) := tr n55 (cst (st (4*q-2) (by unfold dom; omega)) rfl (l19 q (by omega)).2.1 : R (4*q-2) (10*q))
  have n58 : R 2 (20*q+6) := tr n56 (hR.symm (cst (e1_0 (q-3) (by omega)) (by omega) (by omega) : R (20*q+6) (4*q+2)))
  have n59 : R 2 (10*q+4) := tr n57 (cst (st (10*q) (by unfold dom; omega)) rfl (l8 q (by omega)).2.2 : R (10*q) (10*q+4))
  have n60 : R 2 (24*q-6) := tr n58 (hR.symm (cst (G1_0 (q-3) (by omega)) (by omega) (by omega) : R (24*q-6) (20*q+6)))
  have n61 : R 2 (12*q-2) := tr n59 (cst (G2_0 (q-3) (by omega)) (by omega) (by omega) : R (10*q+4) (12*q-2))
  have n62 : R 2 (10*q-2) := tr n59 (cst (e2_0 (0) (by omega)) (by omega) (by omega) : R (10*q+4) (10*q-2))
  have n63 : R 2 (6*q-4) := tr n60 (cst (e1_0 (0) (by omega)) (by omega) (by omega) : R (24*q-6) (6*q-4))
  have n64 : R 2 (4*q-8) := tr n61 (hR.symm (cst (e3_0 (q-4) (by omega)) (by omega) (by omega) : R (4*q-8) (12*q-2)))
  have n65 : R 2 (24*q-8) := tr n63 (cst (e0_1 (1) (by omega)) (by omega) (by omega) : R (6*q-4) (24*q-8))
  have n66 : R 2 (8) := tr n64 (hR.symm (cst (G3_0 (q-4) (by omega)) (by omega) (by omega) : R (8) (4*q-8)))
  have n67 : R 2 (14*q-4) := tr n65 (cst (e2_1 (1) (by omega)) (by omega) (by omega) : R (24*q-8) (14*q-4))
  have n68 : R 2 (6*q+4) := tr n66 (hR.symm (cst (e1_1 (0) (by omega)) (by omega) (by omega) : R (6*q+4) (8)))
  have n69 : R 2 (14*q+4) := tr n67 (cst (e3_2 (0) (by omega)) (by omega) (by omega) : R (14*q-4) (14*q+4))
  have n70 : R 2 (6) := tr n68 (hR.symm (cst (e0_0 (0) (by omega)) (by omega) (by omega) : R (6) (6*q+4)))
  have A0_0 : ∀ j, j < q-2 → R 2 (6 + 4*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ q-4) ∨ j = q-3 by omega) with e | e
    · exact tr n70 (cst (G0_0 (j-0) (by omega)) (by omega) (by omega))
    · exact cst n30 rfl (by omega)
  have A0_1 : ∀ j, j < q-2 → R 2 (6*q-2 - 2*j) := by
    intro j hj
    rcases (show (1 ≤ j ∧ j ≤ q-3) ∨ j = 0 by omega) with e | e
    · exact tr n63 (cst (G0_1 (j-1) (by omega)) (by omega) (by omega))
    · exact cst n47 rfl (by omega)
  have A0_2 : ∀ j, j < q-2 → R 2 (18*q-2 - 2*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ q-3) by omega) with e
    · exact tr n31 (cst (G0_2 (j-0) (by omega)) (by omega) (by omega))
  have A1_0 : ∀ j, j < q-2 → R 2 (24*q-6 - 4*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ q-3) by omega) with e
    · exact tr n60 (cst (G1_0 (j-0) (by omega)) (by omega) (by omega))
  have A1_1 : ∀ j, j < q-2 → R 2 (6*q+4 + 2*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ q-4) ∨ j = q-3 by omega) with e | e
    · exact tr n68 (cst (G1_1 (j-0) (by omega)) (by omega) (by omega))
    · exact cst n32 rfl (by omega)
  have A1_2 : ∀ j, j < q-2 → R 2 (18*q+6 + 2*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ q-3) by omega) with e
    · exact tr n34 (cst (G1_2 (j-0) (by omega)) (by omega) (by omega))
  have A2_0 : ∀ j, j < q-2 → R 2 (10*q+4 + 2*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ q-3) by omega) with e
    · exact tr n59 (cst (G2_0 (j-0) (by omega)) (by omega) (by omega))
  have A2_1 : ∀ j, j < q-2 → R 2 (24*q-4 - 4*j) := by
    intro j hj
    rcases (show (1 ≤ j ∧ j ≤ q-3) ∨ j = 0 by omega) with e | e
    · exact tr n65 (cst (G2_1 (j-1) (by omega)) (by omega) (by omega))
    · exact cst n49 rfl (by omega)
  have A2_2 : ∀ j, j < q-2 → R 2 (14*q+4 + 2*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ q-4) ∨ j = q-3 by omega) with e | e
    · exact tr n69 (cst (G2_2 (j-0) (by omega)) (by omega) (by omega))
    · exact cst n28 rfl (by omega)
  have A3_0 : ∀ j, j < q-2 → R 2 (8 + 4*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ q-4) ∨ j = q-3 by omega) with e | e
    · exact tr n66 (cst (G3_0 (j-0) (by omega)) (by omega) (by omega))
    · exact cst n35 rfl (by omega)
  have A3_1 : ∀ j, j < q-2 → R 2 (10*q-2 - 2*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ q-3) by omega) with e
    · exact tr n62 (cst (G3_1 (j-0) (by omega)) (by omega) (by omega))
  have A3_2 : ∀ j, j < q-2 → R 2 (14*q-4 - 2*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ q-4) ∨ j = q-3 by omega) with e | e
    · exact tr n67 (cst (G3_2 (j-0) (by omega)) (by omega) (by omega))
    · exact cst n26 rfl (by omega)
  have A4_2 : ∀ j, j < 3*q-3 → R 2 (18*q-3 - 2*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ 3*q-4) by omega) with e
    · exact tr n11 (cst (G4_2 (j-0) (by omega)) (by omega) (by omega))
  have A5_2 : ∀ j, j < 3*q-3 → R 2 (18*q+7 + 2*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ 3*q-4) by omega) with e
    · exact tr n14 (cst (G5_2 (j-0) (by omega)) (by omega) (by omega))
  have A6_2 : ∀ j, j < 3*q-3 → R 2 (6*q+1 - 2*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ 3*q-4) by omega) with e
    · exact tr n10 (cst (G6_2 (j-0) (by omega)) (by omega) (by omega))
  have A7_2 : ∀ j, j < 3*q-3 → R 2 (6*q+5 + 2*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ 3*q-4) by omega) with e
    · exact tr n8 (cst (G7_2 (j-0) (by omega)) (by omega) (by omega))
  exact cov1 q hq (fun y => R 2 y) A0_0 A0_1 A0_2 A1_0 A1_1 A1_2 A2_0 A2_1 A2_2 A3_0 A3_1 A3_2 A4_2 A5_2 A6_2 A7_2
    n54 n51 n57 n9 n43 n4 n3 n18 n29 n45 n56 n38 n53 n46 n0 n39 n52 n55 n40 n37 n24 n44 n41 n2 n42 n22 n50 n1 n48 n20 n25 n27 n21 n23 n17 n19 n12 n15 n7 n5

end CycSeven.A
end

section
open Equiv
namespace CycSeven.A

lemma apx (q : ℕ) (hq : 5 ≤ q) : ∀ j < 5, ∀ p < 2, 2 ≤ D q j p ∧ D q j p + 2 ≤ 24*q+2 ∧ D q j p % 2 = 1 ∧
    ph q ((p + D q j p) % 2) (24*q+2 + j) = 24*q+2 - D q j p := by
  intro j hj p hp
  interval_cases j <;> interval_cases p
  · have e : D q 0 0 = 6*q+1 := by unfold D; simp
    rw [e, show (0 + (6*q+1)) % 2 = 1 by omega]
    refine ⟨by omega, by omega, by omega, ?_⟩
    exact (l24 q (by omega)).2.trans (by omega)
  · have e : D q 0 1 = 6*q+3 := by unfold D; simp
    rw [e, show (1 + (6*q+3)) % 2 = 0 by omega]
    refine ⟨by omega, by omega, by omega, ?_⟩
    exact (l25 q (by omega)).2.trans (by omega)
  · have e : D q 1 0 = 12*q+3 := by unfold D; simp
    rw [e, show (0 + (12*q+3)) % 2 = 1 by omega]
    refine ⟨by omega, by omega, by omega, ?_⟩
    exact (l26 q (by omega)).2.trans (by omega)
  · have e : D q 1 1 = 18*q+1 := by unfold D; simp
    rw [e, show (1 + (18*q+1)) % 2 = 0 by omega]
    refine ⟨by omega, by omega, by omega, ?_⟩
    exact (l27 q (by omega)).2.trans (by omega)
  · have e : D q 2 0 = 6*q+3 := by unfold D; simp
    rw [e, show (0 + (6*q+3)) % 2 = 1 by omega]
    refine ⟨by omega, by omega, by omega, ?_⟩
    exact (l28 q (by omega)).2.trans (by omega)
  · have e : D q 2 1 = 12*q-1 := by unfold D; simp
    rw [e, show (1 + (12*q-1)) % 2 = 0 by omega]
    refine ⟨by omega, by omega, by omega, ?_⟩
    exact (l29 q (by omega)).2.trans (by omega)
  · have e : D q 3 0 = 18*q+1 := by unfold D; simp
    rw [e, show (0 + (18*q+1)) % 2 = 1 by omega]
    refine ⟨by omega, by omega, by omega, ?_⟩
    exact (l30 q (by omega)).2.trans (by omega)
  · have e : D q 3 1 = 18*q-1 := by unfold D; simp
    rw [e, show (1 + (18*q-1)) % 2 = 0 by omega]
    refine ⟨by omega, by omega, by omega, ?_⟩
    exact (l31 q (by omega)).2.trans (by omega)
  · have e : D q 4 0 = 6*q-3 := by unfold D; simp
    rw [e, show (0 + (6*q-3)) % 2 = 1 by omega]
    refine ⟨by omega, by omega, by omega, ?_⟩
    exact (l32 q (by omega)).2.trans (by omega)
  · have e : D q 4 1 = 18*q+3 := by unfold D; simp
    rw [e, show (1 + (18*q+3)) % 2 = 0 by omega]
    refine ⟨by omega, by omega, by omega, ?_⟩
    exact (l33 q (by omega)).2.trans (by omega)

lemma sums (q : ℕ) (hq : 5 ≤ q) : ∀ j < 5, Nat.gcd (D q j 0 + D q j 1) (24*q+2) = 2 := by
  intro j hj
  interval_cases j
  · have e : D q 0 0 + D q 0 1 = 12*q+4 := by unfold D; simp; omega
    rw [e]; exact gcd_two 2 1 6 (by omega) (by omega) (by omega) (by omega)
  · have e : D q 1 0 + D q 1 1 = 30*q+4 := by unfold D; simp; omega
    rw [e]; exact gcd_two 4 5 6 (by omega) (by omega) (by omega) (by omega)
  · have e : D q 2 0 + D q 2 1 = 18*q+2 := by unfold D; simp; omega
    rw [e]; exact gcd_two 4 3 2 (by omega) (by omega) (by omega) (by omega)
  · have e : D q 3 0 + D q 3 1 = 36*q := by unfold D; simp; omega
    rw [e]; exact gcd_two 2 3 6 (by omega) (by omega) (by omega) (by omega)
  · have e : D q 4 0 + D q 4 1 = 24*q := by unfold D; simp; omega
    rw [e]; exact gcd_two 1 1 2 (by omega) (by omega) (by omega) (by omega)

theorem bas (q : ℕ) (hq : 5 ≤ q) : Bas (24*q+2) (ph q) (D q) where
  ev := by omega
  big := by omega
  z := by
    intro p x hx
    unfold ph; split_ifs
    · exact z0 q (by omega) x hx
    · exact z1 q (by omega) x hx
  F := by
    intro p hp x hx
    interval_cases p
    · exact facts0 q hq x hx
    · exact facts1 q hq x hx
  A := apx q hq
  S := sums q hq
  C := by
    intro p hp R hR st x y hx hy
    interval_cases p
    · exact hR.trans (hR.symm (conn0 q hq R hR st x hx)) (conn0 q hq R hR st y hy)
    · exact hR.trans (hR.symm (conn1 q hq R hR st x hx)) (conn1 q hq R hR st y hy)

end CycSeven.A
end

section
open Equiv
namespace CycSeven.A

set_option maxHeartbeats 4000000 in
theorem connH (q : ℕ) (hq : 5 ≤ q) (R : ℕ → ℕ → Prop) (hR : Equivalence R)
    (st : ∀ x, dom (24*q+2) x → x ≠ 24*q+6 → x ≠ 6*q+1 → x ≠ 18*q+1 → R x (ph q 0 x)) (a0 : R (24*q+6) (24*q+5)) (a1 : R (6*q+1) (6*q-1)) (a2 : R (18*q+1) (24*q+2)) :
    ∀ y, dom (24*q+2) y → R 2 y := by
  have cst : ∀ {a b a' b' : ℕ}, R a b → a = a' → b = b' → R a' b' := fun h e1 e2 => e1 ▸ e2 ▸ h
  have tr : ∀ {a b c : ℕ}, R a b → R b c → R a c := fun h1 h2 => hR.trans h1 h2
  have e4_0 : ∀ j, j < 3*q-3 → R (10 + 4*j) (6*q+5 + 2*j) := by
    intro j hj
    exact cst (st (10 + 4*j) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l4 q (by omega) j hj).1
  have e4_1 : ∀ j, j < 3*q-3 → R (6*q-5 - 2*j) (24*q-8 - 4*j) := by
    intro j hj
    exact cst (st (6*q-5 - 2*j) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l4 q (by omega) j hj).2.1
  have e5_0 : ∀ j, j < 3*q-3 → R (24*q-10 - 4*j) (6*q-5 - 2*j) := by
    intro j hj
    exact cst (st (24*q-10 - 4*j) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l5 q (by omega) j hj).1
  have e5_1 : ∀ j, j < 3*q-3 → R (6*q+7 + 2*j) (12 + 4*j) := by
    intro j hj
    exact cst (st (6*q+7 + 2*j) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l5 q (by omega) j hj).2.1
  have e6_0 : ∀ j, j < 3*q-3 → R (4 + 4*j) (18*q+1 + 2*j) := by
    intro j hj
    exact cst (st (4 + 4*j) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l6 q (by omega) j hj).1
  have e6_1 : ∀ j, j < 3*q-3 → R (18*q-3 - 2*j) (24*q-2 - 4*j) := by
    intro j hj
    exact cst (st (18*q-3 - 2*j) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l6 q (by omega) j hj).2.1
  have e7_0 : ∀ j, j < 3*q-3 → R (24*q-4 - 4*j) (18*q-3 - 2*j) := by
    intro j hj
    exact cst (st (24*q-4 - 4*j) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l7 q (by omega) j hj).1
  have e7_1 : ∀ j, j < 3*q-3 → R (18*q+3 + 2*j) (6 + 4*j) := by
    intro j hj
    exact cst (st (18*q+3 + 2*j) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l7 q (by omega) j hj).2.1
  have g4_0 : ∀ j, j + 1 < 3*q-4 → R (10 + 4*(j+1)) (10 + 4*(j+0)) := by
    intro j hj
    have w0 : R (10 + 4*(j+1)) (6*q+5 + 2*(j+1)) := cst (e4_0 (j+1) (by omega)) (by omega) (by omega)
    have w1 : R (6*q+5 + 2*(j+1)) (12 + 4*(j+0)) := cst (e5_1 (j+0) (by omega)) (by omega) (by omega)
    have w2 : R (12 + 4*(j+0)) (18*q+1 + 2*(j+2)) := cst (e6_0 (j+2) (by omega)) (by omega) (by omega)
    have w3 : R (18*q+1 + 2*(j+2)) (6 + 4*(j+1)) := cst (e7_1 (j+1) (by omega)) (by omega) (by omega)
    exact cst (tr (tr (tr w0 w1) w2) w3) rfl (by omega)
  have G4_0 : ∀ j, j + 1 ≤ 3*q-4 → R (10 + 4*(0)) (10 + 4*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g4_0 j (by omega)
      exact tr i (cst (hR.symm w) (by omega) (by omega))
  have g4_1 : ∀ j, j + 1 < 3*q-4 → R (6*q-5 - 2*(j+1)) (6*q-5 - 2*(j+0)) := by
    intro j hj
    have w0 : R (6*q-5 - 2*(j+1)) (24*q-8 - 4*(j+1)) := cst (e4_1 (j+1) (by omega)) (by omega) (by omega)
    have w1 : R (24*q-8 - 4*(j+1)) (18*q-3 - 2*(j+2)) := cst (e7_0 (j+2) (by omega)) (by omega) (by omega)
    have w2 : R (18*q-3 - 2*(j+2)) (24*q-2 - 4*(j+2)) := cst (e6_1 (j+2) (by omega)) (by omega) (by omega)
    have w3 : R (24*q-2 - 4*(j+2)) (6*q-5 - 2*(j+0)) := cst (e5_0 (j+0) (by omega)) (by omega) (by omega)
    exact cst (tr (tr (tr w0 w1) w2) w3) rfl (by omega)
  have G4_1 : ∀ j, j + 1 ≤ 3*q-4 → R (6*q-5 - 2*(0)) (6*q-5 - 2*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g4_1 j (by omega)
      exact tr i (cst (hR.symm w) (by omega) (by omega))
  have g5_0 : ∀ j, j + 1 < 3*q-4 → R (24*q-10 - 4*(j+1)) (24*q-10 - 4*(j+0)) := by
    intro j hj
    have w0 : R (24*q-10 - 4*(j+1)) (6*q-5 - 2*(j+1)) := cst (e5_0 (j+1) (by omega)) (by omega) (by omega)
    have w1 : R (6*q-5 - 2*(j+1)) (24*q-8 - 4*(j+1)) := cst (e4_1 (j+1) (by omega)) (by omega) (by omega)
    have w2 : R (24*q-8 - 4*(j+1)) (18*q-3 - 2*(j+2)) := cst (e7_0 (j+2) (by omega)) (by omega) (by omega)
    have w3 : R (18*q-3 - 2*(j+2)) (24*q-2 - 4*(j+2)) := cst (e6_1 (j+2) (by omega)) (by omega) (by omega)
    exact cst (tr (tr (tr w0 w1) w2) w3) rfl (by omega)
  have G5_0 : ∀ j, j + 1 ≤ 3*q-4 → R (24*q-10 - 4*(0)) (24*q-10 - 4*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g5_0 j (by omega)
      exact tr i (cst (hR.symm w) (by omega) (by omega))
  have g5_1 : ∀ j, j + 1 < 3*q-5 → R (6*q+7 + 2*(j+1)) (6*q+7 + 2*(j+0)) := by
    intro j hj
    have w0 : R (6*q+7 + 2*(j+1)) (12 + 4*(j+1)) := cst (e5_1 (j+1) (by omega)) (by omega) (by omega)
    have w1 : R (12 + 4*(j+1)) (18*q+1 + 2*(j+3)) := cst (e6_0 (j+3) (by omega)) (by omega) (by omega)
    have w2 : R (18*q+1 + 2*(j+3)) (6 + 4*(j+2)) := cst (e7_1 (j+2) (by omega)) (by omega) (by omega)
    have w3 : R (6 + 4*(j+2)) (6*q+5 + 2*(j+1)) := cst (e4_0 (j+1) (by omega)) (by omega) (by omega)
    exact cst (tr (tr (tr w0 w1) w2) w3) rfl (by omega)
  have G5_1 : ∀ j, j + 1 ≤ 3*q-5 → R (6*q+7 + 2*(0)) (6*q+7 + 2*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g5_1 j (by omega)
      exact tr i (cst (hR.symm w) (by omega) (by omega))
  have g6_0 : ∀ j, j + 3 < 3*q-3 → R (4 + 4*(j+3)) (4 + 4*(j+2)) := by
    intro j hj
    have w0 : R (4 + 4*(j+3)) (18*q+1 + 2*(j+3)) := cst (e6_0 (j+3) (by omega)) (by omega) (by omega)
    have w1 : R (18*q+1 + 2*(j+3)) (6 + 4*(j+2)) := cst (e7_1 (j+2) (by omega)) (by omega) (by omega)
    have w2 : R (6 + 4*(j+2)) (6*q+5 + 2*(j+1)) := cst (e4_0 (j+1) (by omega)) (by omega) (by omega)
    have w3 : R (6*q+5 + 2*(j+1)) (12 + 4*(j+0)) := cst (e5_1 (j+0) (by omega)) (by omega) (by omega)
    exact cst (tr (tr (tr w0 w1) w2) w3) rfl (by omega)
  have G6_0 : ∀ j, j + 3 ≤ 3*q-3 → R (4 + 4*(2)) (4 + 4*(j+2)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g6_0 j (by omega)
      exact tr i (cst (hR.symm w) (by omega) (by omega))
  have g6_1 : ∀ j, j + 2 < 3*q-3 → R (18*q-3 - 2*(j+2)) (18*q-3 - 2*(j+1)) := by
    intro j hj
    have w0 : R (18*q-3 - 2*(j+2)) (24*q-2 - 4*(j+2)) := cst (e6_1 (j+2) (by omega)) (by omega) (by omega)
    have w1 : R (24*q-2 - 4*(j+2)) (6*q-5 - 2*(j+0)) := cst (e5_0 (j+0) (by omega)) (by omega) (by omega)
    have w2 : R (6*q-5 - 2*(j+0)) (24*q-8 - 4*(j+0)) := cst (e4_1 (j+0) (by omega)) (by omega) (by omega)
    have w3 : R (24*q-8 - 4*(j+0)) (18*q-3 - 2*(j+1)) := cst (e7_0 (j+1) (by omega)) (by omega) (by omega)
    exact cst (tr (tr (tr w0 w1) w2) w3) rfl (by omega)
  have G6_1 : ∀ j, j + 2 ≤ 3*q-3 → R (18*q-3 - 2*(1)) (18*q-3 - 2*(j+1)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g6_1 j (by omega)
      exact tr i (cst (hR.symm w) (by omega) (by omega))
  have g7_0 : ∀ j, j + 2 < 3*q-3 → R (24*q-4 - 4*(j+2)) (24*q-4 - 4*(j+1)) := by
    intro j hj
    have w0 : R (24*q-4 - 4*(j+2)) (18*q-3 - 2*(j+2)) := cst (e7_0 (j+2) (by omega)) (by omega) (by omega)
    have w1 : R (18*q-3 - 2*(j+2)) (24*q-2 - 4*(j+2)) := cst (e6_1 (j+2) (by omega)) (by omega) (by omega)
    have w2 : R (24*q-2 - 4*(j+2)) (6*q-5 - 2*(j+0)) := cst (e5_0 (j+0) (by omega)) (by omega) (by omega)
    have w3 : R (6*q-5 - 2*(j+0)) (24*q-8 - 4*(j+0)) := cst (e4_1 (j+0) (by omega)) (by omega) (by omega)
    exact cst (tr (tr (tr w0 w1) w2) w3) rfl (by omega)
  have G7_0 : ∀ j, j + 2 ≤ 3*q-3 → R (24*q-4 - 4*(1)) (24*q-4 - 4*(j+1)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g7_0 j (by omega)
      exact tr i (cst (hR.symm w) (by omega) (by omega))
  have g7_1 : ∀ j, j + 2 < 3*q-3 → R (18*q+3 + 2*(j+2)) (18*q+3 + 2*(j+1)) := by
    intro j hj
    have w0 : R (18*q+3 + 2*(j+2)) (6 + 4*(j+2)) := cst (e7_1 (j+2) (by omega)) (by omega) (by omega)
    have w1 : R (6 + 4*(j+2)) (6*q+5 + 2*(j+1)) := cst (e4_0 (j+1) (by omega)) (by omega) (by omega)
    have w2 : R (6*q+5 + 2*(j+1)) (12 + 4*(j+0)) := cst (e5_1 (j+0) (by omega)) (by omega) (by omega)
    have w3 : R (12 + 4*(j+0)) (18*q+1 + 2*(j+2)) := cst (e6_0 (j+2) (by omega)) (by omega) (by omega)
    exact cst (tr (tr (tr w0 w1) w2) w3) rfl (by omega)
  have G7_1 : ∀ j, j + 2 ≤ 3*q-3 → R (18*q+3 + 2*(1)) (18*q+3 + 2*(j+1)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g7_1 j (by omega)
      exact tr i (cst (hR.symm w) (by omega) (by omega))
  have n0 : R 2 (2) := hR.refl _
  have n1 : R 2 (12*q-6) := tr n0 (cst (st (2) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l10 q (by omega)).1 : R (2) (12*q-6))
  have n2 : R 2 (24*q-3) := tr n0 (hR.symm (cst (st (24*q-3) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l13 q (by omega)).1 : R (24*q-3) (2)))
  have n3 : R 2 (12*q-3) := tr n1 (cst (e4_0 (3*q-4) (by omega)) (by omega) (by omega) : R (12*q-6) (12*q-3))
  have n4 : R 2 (24*q-1) := tr n2 (hR.symm (cst (st (24*q-1) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l21 q (by omega)).1 : R (24*q-1) (24*q-3)))
  have n5 : R 2 (12*q-8) := tr n3 (cst (e5_1 (3*q-5) (by omega)) (by omega) (by omega) : R (12*q-3) (12*q-8))
  have n6 : R 2 (12*q-2) := tr n4 (hR.symm (cst (st (12*q-2) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l11 q (by omega)).1 : R (12*q-2) (24*q-1)))
  have n7 : R 2 (24*q) := tr n5 (cst (st (12*q-8) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l10 q (by omega)).2.1 : R (12*q-8) (24*q))
  have n8 : R 2 (24*q-2) := tr n6 (hR.symm (cst (st (24*q-2) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l14 q (by omega)).1 : R (24*q-2) (12*q-2)))
  have n9 : R 2 (24*q-5) := tr n7 (cst (st (24*q) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l13 q (by omega)).2.2 : R (24*q) (24*q-5))
  have n10 : R 2 (18*q-3) := tr n8 (hR.symm (cst (e6_1 (0) (by omega)) (by omega) (by omega) : R (18*q-3) (24*q-2)))
  have n11 : R 2 (18*q+5) := tr n9 (hR.symm (cst (G7_1 (3*q-5) (by omega)) (by omega) (by omega) : R (18*q+5) (24*q-5)))
  have n12 : R 2 (24*q-4) := tr n10 (hR.symm (cst (e7_0 (0) (by omega)) (by omega) (by omega) : R (24*q-4) (18*q-3)))
  have n13 : R 2 (12) := tr n11 (hR.symm (cst (e6_0 (2) (by omega)) (by omega) (by omega) : R (12) (18*q+5)))
  have n14 : R 2 (10) := tr n11 (cst (e7_1 (1) (by omega)) (by omega) (by omega) : R (18*q+5) (10))
  have n15 : R 2 (12*q-4) := tr n12 (hR.symm (cst (st (12*q-4) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l12 q (by omega)).2.1 : R (12*q-4) (24*q-4)))
  have n16 : R 2 (6*q+7) := tr n13 (hR.symm (cst (e5_1 (0) (by omega)) (by omega) (by omega) : R (6*q+7) (12)))
  have n17 : R 2 (6*q+5) := tr n14 (cst (e4_0 (0) (by omega)) (by omega) (by omega) : R (10) (6*q+5))
  have n18 : R 2 (12*q-1) := tr n15 (hR.symm (cst (e5_1 (3*q-4) (by omega)) (by omega) (by omega) : R (12*q-1) (12*q-4)))
  have n19 : R 2 (8) := tr n17 (cst (st (6*q+5) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l9 q (by omega)).1 : R (6*q+5) (8))
  have n20 : R 2 (6*q-1) := tr n18 (hR.symm (cst (st (6*q-1) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l15 q (by omega)).1 : R (6*q-1) (12*q-1)))
  have n21 : R 2 (18*q+3) := tr n19 (cst (e6_0 (1) (by omega)) (by omega) (by omega) : R (8) (18*q+3))
  have n22 : R 2 (6*q+1) := tr n20 (hR.symm (a1 : R (6*q+1) (6*q-1)))
  have n23 : R 2 (6) := tr n21 (cst (e7_1 (0) (by omega)) (by omega) (by omega) : R (18*q+3) (6))
  have n24 : R 2 (24*q+3) := tr n22 (hR.symm (cst (st (24*q+3) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l27 q (by omega)).2 : R (24*q+3) (6*q+1)))
  have n25 : R 2 (12*q+2) := tr n23 (cst (st (6) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l12 q (by omega)).1 : R (6) (12*q+2))
  have n26 : R 2 (12*q+3) := tr n24 (hR.symm (cst (st (12*q+3) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l26 q (by omega)).1 : R (12*q+3) (24*q+3)))
  have n27 : R 2 (4) := tr n25 (cst (st (12*q+2) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l14 q (by omega)).2.1 : R (12*q+2) (4))
  have n28 : R 2 (24*q+4) := tr n26 (hR.symm (cst (st (24*q+4) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l29 q (by omega)).2 : R (24*q+4) (12*q+3)))
  have n29 : R 2 (18*q+1) := tr n27 (cst (e6_0 (0) (by omega)) (by omega) (by omega) : R (4) (18*q+1))
  have n30 : R 2 (6*q+3) := tr n28 (hR.symm (cst (st (6*q+3) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l28 q (by omega)).1 : R (6*q+3) (24*q+4)))
  have n31 : R 2 (24*q+2) := tr n29 (a2 : R (18*q+1) (24*q+2))
  have n32 : R 2 (24*q+5) := tr n30 (hR.symm (cst (st (24*q+5) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l31 q (by omega)).2 : R (24*q+5) (6*q+3)))
  have n33 : R 2 (18*q-1) := tr n31 (cst (st (24*q+2) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l25 q (by omega)).2 : R (24*q+2) (18*q-1))
  have n34 : R 2 (24*q+6) := tr n32 (hR.symm (a0 : R (24*q+6) (24*q+5)))
  have n35 : R 2 (12*q+1) := tr n33 (cst (st (18*q-1) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l16 q (by omega)).1 : R (18*q-1) (12*q+1))
  have n36 : R 2 (6*q-3) := tr n34 (hR.symm (cst (st (6*q-3) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l32 q (by omega)).1 : R (6*q-3) (24*q+6)))
  have n37 : R 2 (12*q+4) := tr n35 (cst (st (12*q+1) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l11 q (by omega)).2.1 : R (12*q+1) (12*q+4))
  have n38 : R 2 (24*q-6) := tr n36 (hR.symm (cst (st (24*q-6) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l9 q (by omega)).2.2 : R (24*q-6) (6*q-3)))
  have n39 : R 2 (12*q) := tr n37 (cst (st (12*q+4) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l14 q (by omega)).2.2 : R (12*q+4) (12*q))
  have n40 : R 2 (18*q-5) := tr n38 (hR.symm (cst (e6_1 (1) (by omega)) (by omega) (by omega) : R (18*q-5) (24*q-6)))
  have n41 : R 2 (12*q+6) := tr n39 (cst (st (12*q) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l12 q (by omega)).2.2 : R (12*q) (12*q+6))
  have n42 : R 2 (24*q-8) := tr n40 (hR.symm (cst (e7_0 (1) (by omega)) (by omega) (by omega) : R (24*q-8) (18*q-5)))
  have n43 : R 2 (3) := tr n41 (cst (e5_0 (3*q-4) (by omega)) (by omega) (by omega) : R (12*q+6) (3))
  have n44 : R 2 (6*q-5) := tr n42 (hR.symm (cst (e4_1 (0) (by omega)) (by omega) (by omega) : R (6*q-5) (24*q-8)))
  have n45 : R 2 (12*q+8) := tr n43 (cst (e4_1 (3*q-4) (by omega)) (by omega) (by omega) : R (3) (12*q+8))
  have n46 : R 2 (24*q-10) := tr n44 (hR.symm (cst (e5_0 (0) (by omega)) (by omega) (by omega) : R (24*q-10) (6*q-5)))
  have A4_0 : ∀ j, j < 3*q-3 → R 2 (10 + 4*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ 3*q-5) ∨ j = 3*q-4 by omega) with e | e
    · exact tr n14 (cst (G4_0 (j-0) (by omega)) (by omega) (by omega))
    · exact cst n1 rfl (by omega)
  have A4_1 : ∀ j, j < 3*q-3 → R 2 (6*q-5 - 2*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ 3*q-5) ∨ j = 3*q-4 by omega) with e | e
    · exact tr n44 (cst (G4_1 (j-0) (by omega)) (by omega) (by omega))
    · exact cst n43 rfl (by omega)
  have A5_0 : ∀ j, j < 3*q-3 → R 2 (24*q-10 - 4*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ 3*q-5) ∨ j = 3*q-4 by omega) with e | e
    · exact tr n46 (cst (G5_0 (j-0) (by omega)) (by omega) (by omega))
    · exact cst n41 rfl (by omega)
  have A5_1 : ∀ j, j < 3*q-3 → R 2 (6*q+7 + 2*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ 3*q-6) ∨ j = 3*q-5 ∨ j = 3*q-4 by omega) with e | e | e
    · exact tr n16 (cst (G5_1 (j-0) (by omega)) (by omega) (by omega))
    · exact cst n3 rfl (by omega)
    · exact cst n18 rfl (by omega)
  have A6_0 : ∀ j, j < 3*q-3 → R 2 (4 + 4*j) := by
    intro j hj
    rcases (show (2 ≤ j ∧ j ≤ 3*q-4) ∨ j = 0 ∨ j = 1 by omega) with e | e | e
    · exact tr n13 (cst (G6_0 (j-2) (by omega)) (by omega) (by omega))
    · exact cst n27 rfl (by omega)
    · exact cst n19 rfl (by omega)
  have A6_1 : ∀ j, j < 3*q-3 → R 2 (18*q-3 - 2*j) := by
    intro j hj
    rcases (show (1 ≤ j ∧ j ≤ 3*q-4) ∨ j = 0 by omega) with e | e
    · exact tr n40 (cst (G6_1 (j-1) (by omega)) (by omega) (by omega))
    · exact cst n10 rfl (by omega)
  have A7_0 : ∀ j, j < 3*q-3 → R 2 (24*q-4 - 4*j) := by
    intro j hj
    rcases (show (1 ≤ j ∧ j ≤ 3*q-4) ∨ j = 0 by omega) with e | e
    · exact tr n42 (cst (G7_0 (j-1) (by omega)) (by omega) (by omega))
    · exact cst n12 rfl (by omega)
  have A7_1 : ∀ j, j < 3*q-3 → R 2 (18*q+3 + 2*j) := by
    intro j hj
    rcases (show (1 ≤ j ∧ j ≤ 3*q-4) ∨ j = 0 by omega) with e | e
    · exact tr n11 (cst (G7_1 (j-1) (by omega)) (by omega) (by omega))
    · exact cst n21 rfl (by omega)
  exact cov0 q hq (fun y => R 2 y) A4_0 A4_1 A5_0 A5_1 A6_0 A6_1 A7_0 A7_1
    n17 n38 n0 n5 n45 n6 n35 n23 n15 n39 n2 n7 n8 n25 n37 n20 n33 n4 n22 n31 n26 n24 n30 n28 n29 n32 n36 n34

end CycSeven.A
end

section
open Equiv
namespace CycSeven

def rots (T : List Cor) : List Cor := T ++ T.map (fun t => (t.2.1, t.2.2, t.1)) ++ T.map (fun t => (t.2.2, t.1, t.2.1))

/-- The code of the vertex at the dart `x` of the ring vertex `v`. -/
def dc (m v x : ℕ) : ℕ := if x < m then up m v x else x

/-- The starting values at the handle vertex: three corners are joined crosswise. -/
def KH (b1 b2 b3 c1 c2 c3 : ℕ) (K : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  K.map fun k => if k.1 = b1 then (b1, c3) else if k.1 = b2 then (b2, c1) else if k.1 = b3 then (b3, c2) else k

lemma mono_inj {N : ℕ} {L : ℕ → ℕ} (h : ∀ i, i + 1 < N → L i < L (i+1)) :
    ∀ i < N, ∀ j < N, L i = L j → i = j := by
  have key : ∀ d i, i + d + 1 < N → L i < L (i + d + 1) := by
    intro d
    induction d with
    | zero => intro i hi; exact h i hi
    | succ d ih => intro i hi; exact (ih i (by omega)).trans (h _ hi)
  intro i hi j hj e
  rcases Nat.lt_trichotomy i j with c | c | c
  · have := key (j - i - 1) i (by omega)
    rw [show i + (j-i-1) + 1 = j by omega] at this; omega
  · exact c
  · have := key (i - j - 1) j (by omega)
    rw [show j + (i-j-1) + 1 = i by omega] at this; omega

lemma mono_lt {N : ℕ} {L : ℕ → ℕ} (h : ∀ i, i + 1 < N → L i < L (i+1)) (i : ℕ) (hi : i < N) : L i ≤ L (N-1) := by
  have : ∀ d, d < N → L (N-1-d) ≤ L (N-1) := by
    intro d
    induction d with
    | zero => intro _; exact le_refl _
    | succ d ih =>
      intro hd
      have := h (N-1-(d+1)) (by omega)
      rw [show N-1-(d+1)+1 = N-1-d by omega] at this
      exact this.le.trans (ih (by omega))
  have := this (N-1-i) (by omega)
  rwa [show N-1-(N-1-i) = i by omega] at this

section
variable {m : ℕ} {ph D : ℕ → ℕ → ℕ}

lemma fv_rr (B : Bas m ph D) {v u d p y w : ℕ} (h : ph p d = y) (hv : v < m ∧ v % 2 = p) (hu : u < m ∧ d < m ∧ (v + d = u ∨ v + d = u + m))
    (hy : y < m ∧ w < m ∧ (v + y = w ∨ v + y = w + m)) : fB m ph D v u = w := by
  rw [fB_ring B hv.1 hu.1, hv.2, show df m v u = d by unfold df; split_ifs <;> omega, h, if_pos hy.1]
  unfold up; split_ifs <;> omega

lemma fv_ra (B : Bas m ph D) {v u d p y : ℕ} (h : ph p d = y) (hv : v < m ∧ v % 2 = p) (hu : u < m ∧ d < m ∧ (v + d = u ∨ v + d = u + m))
    (hy : m ≤ y) : fB m ph D v u = y := by
  rw [fB_ring B hv.1 hu.1, hv.2, show df m v u = d by unfold df; split_ifs <;> omega, h, if_neg (by omega)]

lemma fv_ar (B : Bas m ph D) {v u p y w : ℕ} (h : ph p u = y) (hv : v < m ∧ v % 2 = p) (hu : m ≤ u)
    (hy : y < m ∧ w < m ∧ (v + y = w ∨ v + y = w + m)) : fB m ph D v u = w := by
  rw [fB_ra B hv.1 hu, hv.2, h, if_pos hy.1]
  unfold up; split_ifs <;> omega

/-- The base system plus one handle at `v` is one cycle at `v`. -/
lemma cyc_handle (B : Bas m ph D) {v : ℕ} (hv : v < m) (g : Perm (Fin (m+5)))
    {b1 b2 b3 c1 c2 c3 : ℕ} (hd : dom m b1 ∧ dom m b2 ∧ dom m b3)
    (hg : ∀ u : Fin (m+5), u.val ≠ dc m v b1 → u.val ≠ dc m v b2 → u.val ≠ dc m v b3 → (g u).val = fB m ph D v u.val)
    (g1 : ∀ u : Fin (m+5), u.val = dc m v b1 → (g u).val = dc m v c3)
    (g2 : ∀ u : Fin (m+5), u.val = dc m v b2 → (g u).val = dc m v c1)
    (g3 : ∀ u : Fin (m+5), u.val = dc m v b3 → (g u).val = dc m v c2)
    (hc : dom m c1 ∧ dom m c2 ∧ dom m c3) (hs : b1 ≠ 2 ∧ b2 ≠ 2 ∧ b3 ≠ 2)
    (C : ∀ R : ℕ → ℕ → Prop, Equivalence R → (∀ x, dom m x → x ≠ b1 → x ≠ b2 → x ≠ b3 → R x (ph (v%2) x)) →
      R b1 c3 → R b2 c1 → R b3 c2 → ∀ y, dom m y → R 2 y) : g.IsCycle := by
  have big := B.big
  have hp : v % 2 < 2 := Nat.mod_lt _ (by omega)
  have dl : ∀ x, dom m x → dc m v x < m + 5 := by
    intro x hx; unfold dc up dom at *; split_ifs <;> omega
  have dinj : ∀ x y, dom m x → dom m y → dc m v x = dc m v y → x = y := by
    intro x y hx hy; unfold dc up dom at *; split_ifs <;> omega
  have hn : 0 < m + 5 := by omega
  let pt : ℕ → Fin (m+5) := fun x => ⟨dc m v x % (m+5), Nat.mod_lt _ hn⟩
  have ptv : ∀ x, dom m x → (pt x).val = dc m v x := fun x hx => Nat.mod_eq_of_lt (dl x hx)
  have key : ∀ x, dom m x → x ≠ b1 → x ≠ b2 → x ≠ b3 → g (pt x) = pt (ph (v%2) x) := by
    intro x hx n1 n2 n3
    have f1 := (B.F _ hp _ hx).1
    apply Fin.ext
    rw [hg _ (by rw [ptv x hx]; exact fun E => n1 (dinj _ _ hx hd.1 E))
      (by rw [ptv x hx]; exact fun E => n2 (dinj _ _ hx hd.2.1 E))
      (by rw [ptv x hx]; exact fun E => n3 (dinj _ _ hx hd.2.2 E)), ptv x hx, ptv _ f1]
    unfold dc
    by_cases c : x < m
    · have w : up m v x < m := by unfold up; split_ifs <;> omega
      have : df m v (up m v x) = x := by unfold df up; split_ifs <;> omega
      rw [if_pos c, fB_ring B hv w, this]
    · rw [if_neg c, fB_ra B hv (by omega)]
  have sc : ∀ x y, g (pt x) = pt y → g.SameCycle (pt x) (pt y) := fun x y h => by
    rw [← h]; exact Perm.sameCycle_apply_right.2 (Perm.SameCycle.refl _ _)
  have all := C (fun x y => g.SameCycle (pt x) (pt y))
    ⟨fun _ => Perm.SameCycle.refl _ _, fun h => h.symm, fun h1 h2 => h1.trans h2⟩
    (fun x hx n1 n2 n3 => sc _ _ (key x hx n1 n2 n3))
    (sc _ _ (Fin.ext (by rw [g1 _ (ptv _ hd.1), ptv _ hc.2.2])))
    (sc _ _ (Fin.ext (by rw [g2 _ (ptv _ hd.2.1), ptv _ hc.1])))
    (sc _ _ (Fin.ext (by rw [g3 _ (ptv _ hd.2.2), ptv _ hc.2.1])))
  have d2 : dom m 2 := .inl (by omega)
  have sur : ∀ u : Fin (m+5), GB m v u.val → ∃ x, dom m x ∧ pt x = u := by
    intro u hG
    by_cases c : u.val < m
    · refine ⟨df m v u, (GB_df big hv c).1 hG, ?_⟩
      apply Fin.ext; rw [ptv _ ((GB_df big hv c).1 hG)]
      unfold dc up df; split_ifs <;> omega
    · have : dom m u.val := .inr (by omega)
      refine ⟨u.val, this, ?_⟩
      apply Fin.ext; rw [ptv _ this]; simp only [dc, if_neg c]
  refine ⟨pt 2, ?_, ?_⟩
  · rw [key 2 d2 hs.1.symm hs.2.1.symm hs.2.2.symm]
    intro E
    have f := B.F _ hp _ d2
    have E' := congrArg Fin.val E
    rw [ptv _ f.1, ptv _ d2] at E'
    exact f.2.1 (dinj _ _ f.1 d2 E')
  · intro u hu
    have hG : GB m v u.val := by
      by_contra c
      have nb : ∀ b, dom m b → u.val ≠ dc m v b := by
        intro b hb E
        apply c; rw [E]
        unfold GB dc up dom at *; split_ifs <;> omega
      apply hu; apply Fin.ext
      rw [hg _ (nb _ hd.1) (nb _ hd.2.1) (nb _ hd.2.2)]; exact fB_id B (by omega) u.isLt c
    obtain ⟨x, hx, rfl⟩ := sur u hG
    exact all _ hx

/-- Everything together: base system, patch with one handle, and the numbering of the missing path. -/
theorem asm (B : Bas m ph D) (N : ℕ) (L : ℕ → ℕ) (hN : 0 < N) (hL : ∀ i, i + 1 < N → L i < L (i+1)) (hL' : L (N-1) < m + 5)
    (T0 T1 : List Cor) (new del : List (ℕ × ℕ)) (ck : Chk N (rots T0) (rots T1) new del)
    (hold : ∀ t ∈ T0, fB m ph D (L t.1) (L t.2.1) = L t.2.2) (hnew : ∀ p ∈ new, ¬ GB m (L p.1) (L p.2))
    (hv b1 b2 b3 c1 c2 c3 : ℕ) (hvN : hv < N) (hvm : L hv < m)
    (kb : (hv, b1, c1) ∈ rots T0 ∧ (hv, b2, c2) ∈ rots T0 ∧ (hv, b3, c3) ∈ rots T0)
    (dis : b1 ≠ b2 ∧ b1 ≠ b3 ∧ b2 ≠ b3 ∧ c1 ≠ c2 ∧ c1 ≠ c3 ∧ c2 ≠ c3)
    (x1 x2 x3 y1 y2 y3 : ℕ)
    (ex : L b1 = dc m (L hv) x1 ∧ L b2 = dc m (L hv) x2 ∧ L b3 = dc m (L hv) x3 ∧
      L c1 = dc m (L hv) y1 ∧ L c2 = dc m (L hv) y2 ∧ L c3 = dc m (L hv) y3)
    (dx : dom m x1 ∧ dom m x2 ∧ dom m x3) (dy : dom m y1 ∧ dom m y2 ∧ dom m y3) (hs : x1 ≠ 2 ∧ x2 ≠ 2 ∧ x3 ≠ 2)
    (C : ∀ R : ℕ → ℕ → Prop, Equivalence R → (∀ x, dom m x → x ≠ x1 → x ≠ x2 → x ≠ x3 → R x (ph (L hv%2) x)) →
      R x1 y3 → R x2 y1 → R x3 y2 → ∀ y, dom m y → R 2 y)
    (os : ℕ → List Op)
    (fc : ∀ a < N, fin (rots T0) (rots T1) a
      (if a = hv then KH b1 b2 b3 c1 c2 c3 (K0 (rots T0) (rots T1) hv) else K0 (rots T0) (rots T1) a) (os a))
    (pos : ℕ → ℕ) (hp : ∀ v < m + 5, pos v < m + 5) (hpi : ∀ v < m + 5, ∀ u < m + 5, pos v = pos u → v = u)
    (hadj : ∀ v < m + 5, ∀ u < m + 5, (((GB m v u ∧ ∀ p ∈ del, ¬ (v = L p.1 ∧ u = L p.2)) ∨
      ∃ p ∈ new, v = L p.1 ∧ u = L p.2) ↔ pos v ≠ pos u ∧ pos v + 1 ≠ pos u ∧ pos u + 1 ≠ pos v)) :
    ∃ τ : Fin (m+5) → Perm (Fin (m+5)), TriRot (fun i j => i ≠ j ∧ i.val + 1 ≠ j.val ∧ j.val + 1 ≠ i.val) τ := by
  have hn : 0 < m + 5 := by omega
  have Lb : ∀ i < N, L i < m + 5 := fun i hi => (mono_lt hL i hi).trans_lt hL'
  let e : ℕ → Fin (m+5) := fun i => ⟨L i % (m+5), Nat.mod_lt _ hn⟩
  have ev : ∀ i < N, (e i).val = L i := fun i hi => Nat.mod_eq_of_lt (Lb i hi)
  have he : ∀ i < N, ∀ j < N, e i = e j → i = j := by
    intro i hi j hj E
    have := congrArg Fin.val E
    rw [ev i hi, ev j hj] at this
    exact mono_inj hL i hi j hj this
  let G : Fin (m+5) → Fin (m+5) → Prop := fun v u => GB m v.val u.val
  have flt : ∀ v u : Fin (m+5), fB m ph D v.val u.val < m + 5 := by
    intro v u
    by_cases h : GB m v.val u.val
    · exact (fB_tri B v.isLt u.isLt h).1
    · rw [fB_id B v.isLt u.isLt h]; exact u.isLt
  let f : Fin (m+5) → Fin (m+5) → Fin (m+5) := fun v u => ⟨fB m ph D v.val u.val, flt v u⟩
  have hG : ∀ v u, G v u → G v (f v u) ∧ f v u ≠ u ∧ f (f v u) v = u := by
    intro v u h
    obtain ⟨_, a, b, c⟩ := fB_tri B v.isLt u.isLt h
    exact ⟨a, fun E => b (congrArg Fin.val E), Fin.ext c⟩
  have hi : ∀ v u, ¬ G v u → f v u = u := fun v u h => Fin.ext (fB_id B v.isLt u.isLt h)
  have Gs : ∀ v u, G v u → G u v := fun v u h => GB_symm h
  have finj : ∀ v, Function.Injective (f v) := by
    intro v u u' E
    by_cases h : G v u <;> by_cases h' : G v u'
    · rw [← (hG _ _ h).2.2, E, (hG _ _ h').2.2]
    · rw [hi _ _ h'] at E; exact absurd (E ▸ (hG _ _ h).1) h'
    · rw [hi _ _ h] at E; exact absurd (E.symm ▸ (hG _ _ h').1) h
    · rw [hi _ _ h, hi _ _ h'] at E; exact E
  have bc : ∀ v, ∃ g : Perm (Fin (m+5)), g.IsCycle ∧ ∀ u, g u = f v u := by
    intro v
    refine ⟨Equiv.ofBijective (f v) (Finite.injective_iff_bijective.1 (finj v)), ?_, fun u => rfl⟩
    by_cases c : v.val < m
    · exact cyc_ring B c _ (fun u => rfl)
    · exact cyc_apex B (by omega) v.isLt _ (fun u => rfl)
  have hold1 : ∀ t ∈ T0, f (e t.1) (e t.2.1) = e t.2.2 ∧ G (e t.1) (e t.2.1) := by
    intro t ht
    have b := ck.b0 t (by unfold rots; simp [ht])
    have h : f (e t.1) (e t.2.1) = e t.2.2 := by
      apply Fin.ext
      show fB m ph D (e t.1).val (e t.2.1).val = (e t.2.2).val
      rw [ev _ b.1, ev _ b.2.1, ev _ b.2.2.1]; exact hold t ht
    refine ⟨h, ?_⟩
    by_contra c
    rw [hi _ _ c] at h
    exact b.2.2.2 (he _ b.2.1 _ b.2.2.1 h)
  have hold' : ∀ t ∈ rots T0, f (e t.1) (e t.2.1) = e t.2.2 := by
    intro t ht
    simp only [rots, List.mem_append, List.mem_map] at ht
    rcases ht with (ht | ⟨t, ht, rfl⟩) | ⟨t, ht, rfl⟩
    · exact (hold1 t ht).1
    · obtain ⟨h, g⟩ := hold1 t ht
      obtain ⟨g1, _, g3⟩ := hG _ _ g
      rw [h] at g1 g3
      have := (hG _ _ (Gs _ _ g1)).2.2
      rwa [g3] at this
    · obtain ⟨h, g⟩ := hold1 t ht
      have := (hG _ _ g).2.2
      rwa [h] at this
  have hnew' : ∀ p ∈ new, ¬ G (e p.1) (e p.2) := by
    intro p hpn
    obtain ⟨⟨t, ht, a, b⟩, _⟩ := ck.n2 p hpn
    have bd := ck.b1 t ht
    show ¬ GB m (e p.1).val (e p.2).val
    rw [ev _ (a ▸ bd.1), ev _ (b ▸ bd.2.1)]; exact hnew p hpn
  -- the handle
  have B1 := ck.b0 _ kb.1; have B2 := ck.b0 _ kb.2.1; have B3 := ck.b0 _ kb.2.2
  simp only at B1 B2 B3
  have hh : ∃ g, Inv N e (f (e hv)) (KH b1 b2 b3 c1 c2 c3 (K0 (rots T0) (rots T1) hv)) g := by
    obtain ⟨g0, _, gv⟩ := bc (e hv)
    have v1 : g0 (e b1) = e c1 := by rw [gv]; exact hold' _ kb.1
    have v2 : g0 (e b2) = e c2 := by rw [gv]; exact hold' _ kb.2.1
    have v3 : g0 (e b3) = e c3 := by rw [gv]; exact hold' _ kb.2.2
    have n12 : e c1 ≠ e c2 := fun E => dis.2.2.2.1 (he _ B1.2.2.1 _ B2.2.2.1 E)
    have n13 : e c1 ≠ e c3 := fun E => dis.2.2.2.2.1 (he _ B1.2.2.1 _ B3.2.2.1 E)
    have n23 : e c2 ≠ e c3 := fun E => dis.2.2.2.2.2 (he _ B2.2.2.1 _ B3.2.2.1 E)
    set g : Perm (Fin (m+5)) := swap (e c2) (e c3) * (swap (e c1) (e c2) * g0) with hg
    have w1 : g (e b1) = e c3 := by
      rw [hg, Perm.mul_apply, Perm.mul_apply, v1, swap_apply_left, swap_apply_left]
    have w2 : g (e b2) = e c1 := by
      rw [hg, Perm.mul_apply, Perm.mul_apply, v2, swap_apply_right, swap_apply_of_ne_of_ne n12 n13]
    have w3 : g (e b3) = e c2 := by
      rw [hg, Perm.mul_apply, Perm.mul_apply, v3, swap_apply_of_ne_of_ne n13.symm n23.symm, swap_apply_right]
    have wo : ∀ u, u ≠ e b1 → u ≠ e b2 → u ≠ e b3 → g u = f (e hv) u := by
      intro u n1 n2 n3
      have m1 : g0 u ≠ e c1 := fun E => n1 (g0.injective (E.trans v1.symm))
      have m2 : g0 u ≠ e c2 := fun E => n2 (g0.injective (E.trans v2.symm))
      have m3 : g0 u ≠ e c3 := fun E => n3 (g0.injective (E.trans v3.symm))
      rw [hg, Perm.mul_apply, Perm.mul_apply, swap_apply_of_ne_of_ne m1 m2, swap_apply_of_ne_of_ne m2 m3, gv]
    have hvv := ev _ hvN
    obtain ⟨e1, e2, e3, e4, e5, e6⟩ := ex
    have bk : ∀ k ∈ K0 (rots T0) (rots T1) hv, k.1 < N ∧ k.2 < N ∧ f (e hv) (e k.1) = e k.2 := by
      intro k hk
      simp only [K0, List.mem_append, List.mem_map, List.mem_filter, decide_eq_true_eq] at hk
      rcases hk with ⟨t, ⟨m', x⟩, rfl⟩ | ⟨t, ⟨m', x, y⟩, rfl⟩
      · refine ⟨(ck.b0 _ m').2.1, (ck.b0 _ m').2.2.1, ?_⟩
        rw [← x]; exact hold' _ m'
      · refine ⟨(ck.b1 _ m').2.1, (ck.b1 _ m').2.1, ?_⟩
        have := hnew' _ (ck.n1 _ m' y)
        simp only [x] at this
        exact hi _ _ this
    refine ⟨g, ?_, ?_, ?_, ?_⟩
    · refine cyc_handle B hvm g (c1 := y1) (c2 := y2) (c3 := y3) dx ?_ ?_ ?_ ?_ dy hs C
      · intro u n1 n2 n3
        rw [wo u (fun E => n1 (by rw [E, ev _ B1.2.1, e1])) (fun E => n2 (by rw [E, ev _ B2.2.1, e2]))
          (fun E => n3 (by rw [E, ev _ B3.2.1, e3]))]
        show fB m ph D (e hv).val u.val = _
        rw [hvv]
      · intro u h
        rw [show u = e b1 from Fin.ext (by rw [h, ev _ B1.2.1, e1]), w1, ev _ B3.2.2.1, e6]
      · intro u h
        rw [show u = e b2 from Fin.ext (by rw [h, ev _ B2.2.1, e2]), w2, ev _ B1.2.2.1, e4]
      · intro u h
        rw [show u = e b3 from Fin.ext (by rw [h, ev _ B3.2.1, e3]), w3, ev _ B2.2.2.1, e5]
    · intro k hk
      simp only [KH, List.mem_map] at hk
      obtain ⟨k0, hk0, rfl⟩ := hk
      split_ifs
      · exact ⟨B1.2.1, B3.2.2.1⟩
      · exact ⟨B2.2.1, B1.2.2.1⟩
      · exact ⟨B3.2.1, B2.2.2.1⟩
      · exact ⟨(bk _ hk0).1, (bk _ hk0).2.1⟩
    · intro k hk
      simp only [KH, List.mem_map] at hk
      obtain ⟨k0, hk0, rfl⟩ := hk
      split_ifs with q1 q2 q3
      · exact w1
      · exact w2
      · exact w3
      · obtain ⟨z1, z2, z3⟩ := bk _ hk0
        rw [wo _ (fun E => q1 (he _ z1 _ B1.2.1 E)) (fun E => q2 (he _ z1 _ B2.2.1 E)) (fun E => q3 (he _ z1 _ B3.2.1 E))]
        exact z3
    · intro u hu
      have inK : ∀ b c, (hv, b, c) ∈ rots T0 → (b, c) ∈ K0 (rots T0) (rots T1) hv := by
        intro b c h
        simp only [K0, List.mem_append, List.mem_map, List.mem_filter, decide_eq_true_eq]
        exact .inl ⟨_, ⟨h, rfl⟩, rfl⟩
      have key : ∀ k ∈ K0 (rots T0) (rots T1) hv, u ≠ e k.1 := by
        intro k hk
        have := hu _ (List.mem_map.2 ⟨k, hk, rfl⟩)
        split_ifs at this with q1 q2 q3
        · rw [q1]; exact this
        · rw [q2]; exact this
        · rw [q3]; exact this
        · exact this
      exact wo u (key _ (inK _ _ kb.1)) (key _ (inK _ _ kb.2.1)) (key _ (inK _ _ kb.2.2))
  obtain ⟨σ, hσ⟩ := patch G f Gs (fun v => GB_irr) hG hi bc N e he _ _ new del ck hold' hnew' hv _ hh os fc
  -- renumber along the missing path
  let P : Fin (m+5) → Fin (m+5) := fun v => ⟨pos v.val, hp _ v.isLt⟩
  have Pi : Function.Injective P := fun v u E => Fin.ext (hpi _ v.isLt _ u.isLt (congrArg Fin.val E))
  let E := (Equiv.ofBijective P (Finite.injective_iff_bijective.1 Pi)).symm
  have hE : ∀ i, (pos (E i).val) = i.val := by
    intro i
    have : P (E i) = i := Equiv.apply_symm_apply (Equiv.ofBijective P (Finite.injective_iff_bijective.1 Pi)) i
    exact congrArg Fin.val this
  have key : ∀ (p : Perm (Fin (m+5))) (x), E.symm.permCongrHom p x = E.symm (p (E x)) := fun p x => rfl
  have ne : ∀ (p : Perm (Fin (m+5))) (x), E.symm.permCongrHom p x ≠ x ↔ p (E x) ≠ E x := by
    intro p x
    rw [key, Ne, Ne, E.symm_apply_eq]
  have hH : ∀ i j : Fin (m+5), (i ≠ j ∧ i.val + 1 ≠ j.val ∧ j.val + 1 ≠ i.val) ↔
      ((G (E i) (E j) ∧ ∀ p ∈ del, ¬ (E i = e p.1 ∧ E j = e p.2)) ∨ ∃ p ∈ new, E i = e p.1 ∧ E j = e p.2) := by
    intro i j
    have h := hadj _ (E i).isLt _ (E j).isLt
    rw [hE, hE] at h
    rw [Ne, Fin.ext_iff, ← Ne, ← h]
    have a1 : ∀ p ∈ del, ((E i = e p.1 ∧ E j = e p.2) ↔ ((E i).val = L p.1 ∧ (E j).val = L p.2)) := by
      intro p hq
      obtain ⟨⟨t, ht, a, b⟩, _⟩ := ck.d2 p hq
      have bd := ck.b0 t ht
      rw [Fin.ext_iff, Fin.ext_iff, ev _ (a ▸ bd.1), ev _ (b ▸ bd.2.1)]
    have a2 : ∀ p ∈ new, ((E i = e p.1 ∧ E j = e p.2) ↔ ((E i).val = L p.1 ∧ (E j).val = L p.2)) := by
      intro p hq
      obtain ⟨⟨t, ht, a, b⟩, _⟩ := ck.n2 p hq
      have bd := ck.b1 t ht
      rw [Fin.ext_iff, Fin.ext_iff, ev _ (a ▸ bd.1), ev _ (b ▸ bd.2.1)]
    constructor
    · rintro (⟨g, h⟩ | ⟨p, hq, h⟩)
      · exact .inl ⟨g, fun p hq c => h p hq ((a1 p hq).1 c)⟩
      · exact .inr ⟨p, hq, (a2 p hq).2 h⟩
    · rintro (⟨g, h⟩ | ⟨p, hq, h⟩)
      · exact .inl ⟨g, fun p hq c => h p hq ((a1 p hq).2 c)⟩
      · exact .inr ⟨p, hq, (a2 p hq).1 h⟩
  refine ⟨fun i => E.symm.permCongrHom (σ (E i)), ?_, ?_, ?_⟩
  · intro v
    obtain ⟨x, hx, hc⟩ := hσ.cyc (E v)
    refine ⟨E.symm x, ?_, ?_⟩
    · rw [ne, E.apply_symm_apply]; exact hx
    · intro y hy
      rw [ne] at hy
      obtain ⟨k, hk⟩ := hc hy
      refine ⟨k, ?_⟩
      rw [← map_zpow, key, E.apply_symm_apply, hk, E.symm_apply_apply]
  · intro v u
    rw [ne]
    exact (hσ.supp _ _).trans (hH _ _).symm
  · intro u v huv
    simp only [key, E.apply_symm_apply]
    rw [hσ.tri _ _ ((hH _ _).1 huv), E.symm_apply_apply]
end
end CycSeven
end

section
open Equiv
namespace CycSeven.A
private lemma iffA {G D N A : Prop} (n : ¬ N) (d : ¬ D) (h : G ↔ A) : ((G ∧ ¬ D) ∨ N) ↔ A := by tauto
private lemma iffN {G D N A : Prop} (n : N) (h : A) : ((G ∧ ¬ D) ∨ N) ↔ A := by tauto
private lemma iffD {G D N A : Prop} (d : D) (n : ¬ N) (h : ¬ A) : ((G ∧ ¬ D) ∨ N) ↔ A := by tauto

def L (q : ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => 2
  | 2 => 2*q-10
  | 3 => 6*q-2
  | 4 => 6*q-1
  | 5 => 6*q+1
  | 6 => 10*q-1
  | 7 => 12*q-2
  | 8 => 12*q-1
  | 9 => 12*q
  | 10 => 12*q+2
  | 11 => 14*q-7
  | 12 => 14*q-2
  | 13 => 14*q
  | 14 => 18*q-2
  | 15 => 18*q-1
  | 16 => 18*q+1
  | 17 => 18*q+2
  | 18 => 18*q+4
  | 19 => 24*q
  | 20 => 24*q+1
  | 21 => 24*q+2
  | 22 => 24*q+3
  | 23 => 24*q+4
  | 24 => 24*q+5
  | 25 => 24*q+6
  | _ => 0

def T0 : List Cor := [(0, 5, 21), (0, 16, 24), (0, 21, 15), (0, 25, 4), (1, 9, 20), (1, 19, 9), (1, 21, 16), (2, 11, 22), (2, 12, 13), (2, 23, 11), (3, 8, 21), (3, 15, 17), (3, 17, 14), (4, 10, 21), (4, 21, 19), (6, 13, 18), (6, 15, 16), (6, 18, 12), (7, 15, 21), (7, 19, 10), (7, 22, 15), (8, 10, 19), (8, 17, 21), (9, 16, 21), (11, 13, 12), (14, 20, 23), (14, 24, 20), (15, 18, 16)]
def T1 : List Cor := [(0, 5, 21), (0, 16, 15), (0, 21, 4), (0, 25, 24), (1, 9, 16), (1, 19, 20), (1, 21, 9), (2, 11, 13), (2, 12, 11), (2, 23, 22), (3, 8, 17), (3, 15, 14), (3, 17, 21), (4, 10, 19), (4, 21, 25), (6, 13, 12), (6, 15, 18), (6, 18, 16), (7, 8, 10), (7, 19, 8), (7, 22, 21), (9, 20, 19), (10, 21, 19), (11, 22, 23), (12, 13, 18), (14, 15, 17), (14, 24, 23), (15, 16, 21), (15, 21, 22), (16, 24, 21), (20, 23, 24), (21, 24, 25)]
def new : List (ℕ × ℕ) := [(7, 8), (8, 7), (14, 15), (15, 14), (19, 20), (20, 19), (21, 22), (21, 24), (21, 25), (22, 21), (22, 23), (23, 22), (23, 24), (24, 21), (24, 23), (24, 25), (25, 21), (25, 24)]
def del : List (ℕ × ℕ) := [(7, 15), (8, 21), (14, 20), (15, 7), (20, 14), (21, 8)]

def os : ℕ → List Op
  | 0 => [(true, 16, 21, 15), (false, 5, 21, 4)]
  | 1 => [(true, 19, 9, 20), (false, 21, 9, 16)]
  | 2 => [(true, 23, 11, 22), (false, 12, 11, 13)]
  | 3 => [(true, 15, 17, 14), (false, 8, 17, 21)]
  | 4 => [(true, 10, 21, 19), (false, 0, 21, 25)]
  | 5 => []
  | 6 => [(true, 13, 18, 12), (false, 15, 18, 16)]
  | 7 => [(true, 22, 15, 21), (false, 19, 8, 10)]
  | 8 => [(true, 17, 21, 3), (false, 10, 7, 19)]
  | 9 => [(true, 20, 1, 19), (false, 16, 1, 21)]
  | 10 => [(true, 7, 19, 8), (false, 21, 19, 4)]
  | 11 => [(true, 22, 2, 23), (false, 13, 2, 12)]
  | 12 => [(true, 11, 13, 2), (false, 6, 13, 18)]
  | 13 => [(true, 2, 12, 11), (false, 18, 12, 6)]
  | 14 => [(true, 24, 20, 23), (false, 3, 15, 17)]
  | 15 => [(true, 21, 7, 22), (true, 18, 16, 6), (false, 0, 16, 21), (false, 17, 14, 3)]
  | 16 => [(true, 6, 15, 18), (true, 1, 21, 9), (false, 24, 21, 0), (false, 21, 15, 0)]
  | 17 => [(true, 14, 3, 15), (false, 21, 3, 8)]
  | 18 => [(true, 12, 6, 13), (false, 16, 6, 15)]
  | 19 => [(true, 8, 10, 7), (false, 9, 20, 1), (false, 4, 10, 21)]
  | 20 => [(true, 23, 14, 24), (false, 1, 19, 9)]
  | 21 => [(true, 9, 16, 1), (true, 19, 4, 10), (true, 3, 8, 17), (false, 7, 22, 15), (false, 15, 16, 0), (false, 16, 24, 0), (false, 24, 25, 0), (false, 25, 4, 0)]
  | 22 => [(false, 2, 23, 11), (false, 15, 21, 7)]
  | 23 => [(false, 11, 22, 2), (false, 14, 24, 20)]
  | 24 => [(false, 0, 25, 16), (false, 25, 21, 16), (false, 20, 23, 14)]
  | 25 => [(false, 4, 21, 0), (false, 21, 24, 0)]
  | _ => []

set_option maxHeartbeats 4000000 in
theorem ck : Chk 26 (rots T0) (rots T1) new del where
  b0 := by decide +kernel
  b1 := by decide +kernel
  r0 := by decide +kernel
  r1 := by decide +kernel
  u1 := by decide +kernel
  k3 := by decide +kernel
  k4 := by decide +kernel
  n1 := by decide +kernel
  n2 := by decide +kernel
  d1 := by decide +kernel
  d2 := by decide +kernel

set_option maxHeartbeats 4000000 in
theorem fc : ∀ a < 26, fin (rots T0) (rots T1) a
    (if a = 0 then KH 25 5 16 4 21 24 (K0 (rots T0) (rots T1) 0) else K0 (rots T0) (rots T1) a) (os a) := by
  decide +kernel

lemma o0 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q+2) (ph q) (D q)) : fB (24*q+2) (ph q) (D q) (0) (6*q+1) = 24*q+2 := by
  have h : ph q 0 (6*q+1) = 24*q+2 := by
      have h := (l24 q (by omega)).1
      exact (congrArg (ph q 0) (by omega)).trans (h.trans (by omega))
  exact fv_ra B h (by omega) (by omega) (by omega)

lemma o1 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q+2) (ph q) (D q)) : fB (24*q+2) (ph q) (D q) (0) (18*q+1) = 24*q+5 := by
  have h : ph q 0 (18*q+1) = 24*q+5 := by
      have h := (l30 q (by omega)).1
      exact (congrArg (ph q 0) (by omega)).trans (h.trans (by omega))
  exact fv_ra B h (by omega) (by omega) (by omega)

lemma o2 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q+2) (ph q) (D q)) : fB (24*q+2) (ph q) (D q) (0) (24*q+2) = 18*q-1 := by
  have h : ph q 0 (24*q+2) = 18*q-1 := by
      have h := (l25 q (by omega)).2
      exact (congrArg (ph q 0) (by omega)).trans (h.trans (by omega))
  exact fv_ar B h (by omega) (by omega) (by omega)

lemma o3 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q+2) (ph q) (D q)) : fB (24*q+2) (ph q) (D q) (0) (24*q+6) = 6*q-1 := by
  have h : ph q 0 (24*q+6) = 6*q-1 := by
      have h := (l33 q (by omega)).2
      exact (congrArg (ph q 0) (by omega)).trans (h.trans (by omega))
  exact fv_ar B h (by omega) (by omega) (by omega)

lemma o4 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q+2) (ph q) (D q)) : fB (24*q+2) (ph q) (D q) (2) (12*q) = 24*q+1 := by
  have h : ph q 0 (12*q-2) = 24*q-1 := by
      have h := (l11 q (by omega)).1
      exact (congrArg (ph q 0) (by omega)).trans (h.trans (by omega))
  exact fv_rr B h (by omega) (by omega) (by omega)

lemma o5 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q+2) (ph q) (D q)) : fB (24*q+2) (ph q) (D q) (2) (24*q) = 12*q := by
  have h : ph q 0 (24*q-2) = 12*q-2 := by
      have h := (l14 q (by omega)).1
      exact (congrArg (ph q 0) (by omega)).trans (h.trans (by omega))
  exact fv_rr B h (by omega) (by omega) (by omega)

lemma o6 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q+2) (ph q) (D q)) : fB (24*q+2) (ph q) (D q) (2) (24*q+2) = 18*q+1 := by
  have h : ph q 0 (24*q+2) = 18*q-1 := by
      have h := (l25 q (by omega)).2
      exact (congrArg (ph q 0) (by omega)).trans (h.trans (by omega))
  exact fv_ar B h (by omega) (by omega) (by omega)

lemma o7 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q+2) (ph q) (D q)) : fB (24*q+2) (ph q) (D q) (2*q-10) (14*q-7) = 24*q+3 := by
  have h : ph q 0 (12*q+3) = 24*q+3 := by
      have h := (l26 q (by omega)).1
      exact (congrArg (ph q 0) (by omega)).trans (h.trans (by omega))
  exact fv_ra B h (by omega) (by omega) (by omega)

lemma o8 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q+2) (ph q) (D q)) : fB (24*q+2) (ph q) (D q) (2*q-10) (14*q-2) = 14*q := by
  have h : ph q 0 (12*q+8) = 12*q+10 := by
      have h := (l10 q (by omega)).2.2
      exact (congrArg (ph q 0) (by omega)).trans (h.trans (by omega))
  exact fv_rr B h (by omega) (by omega) (by omega)

lemma o9 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q+2) (ph q) (D q)) : fB (24*q+2) (ph q) (D q) (2*q-10) (24*q+4) = 14*q-7 := by
  have h : ph q 0 (24*q+4) = 12*q+3 := by
      have h := (l29 q (by omega)).2
      exact (congrArg (ph q 0) (by omega)).trans (h.trans (by omega))
  exact fv_ar B h (by omega) (by omega) (by omega)

lemma o10 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q+2) (ph q) (D q)) : fB (24*q+2) (ph q) (D q) (6*q-2) (12*q-1) = 24*q+2 := by
  have h : ph q 0 (6*q+1) = 24*q+2 := by
      have h := (l24 q (by omega)).1
      exact (congrArg (ph q 0) (by omega)).trans (h.trans (by omega))
  exact fv_ra B h (by omega) (by omega) (by omega)

lemma o11 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q+2) (ph q) (D q)) : fB (24*q+2) (ph q) (D q) (6*q-2) (18*q-1) = 18*q+2 := by
  have h : ph q 0 (12*q+1) = 12*q+4 := by
      have h := (l11 q (by omega)).2.1
      exact (congrArg (ph q 0) (by omega)).trans (h.trans (by omega))
  exact fv_rr B h (by omega) (by omega) (by omega)

lemma o12 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q+2) (ph q) (D q)) : fB (24*q+2) (ph q) (D q) (6*q-2) (18*q+2) = 18*q-2 := by
  have h : ph q 0 (12*q+4) = 12*q := by
      have h := (l14 q (by omega)).2.2
      exact (congrArg (ph q 0) (by omega)).trans (h.trans (by omega))
  exact fv_rr B h (by omega) (by omega) (by omega)

lemma o13 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q+2) (ph q) (D q)) : fB (24*q+2) (ph q) (D q) (6*q-1) (12*q+2) = 24*q+2 := by
  have h : ph q 1 (6*q+3) = 24*q+2 := by
      have h := (l25 q (by omega)).1
      exact (congrArg (ph q 1) (by omega)).trans (h.trans (by omega))
  exact fv_ra B h (by omega) (by omega) (by omega)

lemma o14 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q+2) (ph q) (D q)) : fB (24*q+2) (ph q) (D q) (6*q-1) (24*q+2) = 24*q := by
  have h : ph q 1 (24*q+2) = 18*q+1 := by
      have h := (l24 q (by omega)).2
      exact (congrArg (ph q 1) (by omega)).trans (h.trans (by omega))
  exact fv_ar B h (by omega) (by omega) (by omega)

lemma o15 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q+2) (ph q) (D q)) : fB (24*q+2) (ph q) (D q) (10*q-1) (14*q) = 18*q+4 := by
  have h : ph q 1 (4*q+1) = 8*q+5 := by
      have h := (l6 q (by omega) (q) (by omega)).2.2
      exact (congrArg (ph q 1) (by omega)).trans (h.trans (by omega))
  exact fv_rr B h (by omega) (by omega) (by omega)

lemma o16 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q+2) (ph q) (D q)) : fB (24*q+2) (ph q) (D q) (10*q-1) (18*q-1) = 18*q+1 := by
  have h : ph q 1 (8*q) = 8*q+2 := by
      have h := (l18 q (by omega)).1
      exact (congrArg (ph q 1) (by omega)).trans (h.trans (by omega))
  exact fv_rr B h (by omega) (by omega) (by omega)

lemma o17 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q+2) (ph q) (D q)) : fB (24*q+2) (ph q) (D q) (10*q-1) (18*q+4) = 14*q-2 := by
  have h : ph q 1 (8*q+5) = 4*q-1 := by
      have h := (l7 q (by omega) (q) (by omega)).2.2
      exact (congrArg (ph q 1) (by omega)).trans (h.trans (by omega))
  exact fv_rr B h (by omega) (by omega) (by omega)

lemma o18 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q+2) (ph q) (D q)) : fB (24*q+2) (ph q) (D q) (12*q-2) (18*q-1) = 24*q+2 := by
  have h : ph q 0 (6*q+1) = 24*q+2 := by
      have h := (l24 q (by omega)).1
      exact (congrArg (ph q 0) (by omega)).trans (h.trans (by omega))
  exact fv_ra B h (by omega) (by omega) (by omega)

lemma o19 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q+2) (ph q) (D q)) : fB (24*q+2) (ph q) (D q) (12*q-2) (24*q) = 12*q+2 := by
  have h : ph q 0 (12*q+2) = 4 := by
      have h := (l14 q (by omega)).2.1
      exact (congrArg (ph q 0) (by omega)).trans (h.trans (by omega))
  exact fv_rr B h (by omega) (by omega) (by omega)

lemma o20 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q+2) (ph q) (D q)) : fB (24*q+2) (ph q) (D q) (12*q-2) (24*q+3) = 18*q-1 := by
  have h : ph q 0 (24*q+3) = 6*q+1 := by
      have h := (l27 q (by omega)).2
      exact (congrArg (ph q 0) (by omega)).trans (h.trans (by omega))
  exact fv_ar B h (by omega) (by omega) (by omega)

lemma o21 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q+2) (ph q) (D q)) : fB (24*q+2) (ph q) (D q) (12*q-1) (12*q+2) = 24*q := by
  have h : ph q 1 (3) = 12*q+1 := by
      have h := (l11 q (by omega)).2.2
      exact (congrArg (ph q 1) (by omega)).trans (h.trans (by omega))
  exact fv_rr B h (by omega) (by omega) (by omega)

lemma o22 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q+2) (ph q) (D q)) : fB (24*q+2) (ph q) (D q) (12*q-1) (18*q+2) = 24*q+2 := by
  have h : ph q 1 (6*q+3) = 24*q+2 := by
      have h := (l25 q (by omega)).1
      exact (congrArg (ph q 1) (by omega)).trans (h.trans (by omega))
  exact fv_ra B h (by omega) (by omega) (by omega)

lemma o23 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q+2) (ph q) (D q)) : fB (24*q+2) (ph q) (D q) (12*q) (18*q+1) = 24*q+2 := by
  have h : ph q 0 (6*q+1) = 24*q+2 := by
      have h := (l24 q (by omega)).1
      exact (congrArg (ph q 0) (by omega)).trans (h.trans (by omega))
  exact fv_ra B h (by omega) (by omega) (by omega)

lemma o24 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q+2) (ph q) (D q)) : fB (24*q+2) (ph q) (D q) (14*q-7) (14*q) = 14*q-2 := by
  have h : ph q 1 (7) = 5 := by
      have h := (l13 q (by omega)).2.1
      exact (congrArg (ph q 1) (by omega)).trans (h.trans (by omega))
  exact fv_rr B h (by omega) (by omega) (by omega)

lemma o25 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q+2) (ph q) (D q)) : fB (24*q+2) (ph q) (D q) (18*q-2) (24*q+1) = 24*q+4 := by
  have h : ph q 0 (6*q+3) = 24*q+4 := by
      have h := (l28 q (by omega)).1
      exact (congrArg (ph q 0) (by omega)).trans (h.trans (by omega))
  exact fv_ra B h (by omega) (by omega) (by omega)

lemma o26 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q+2) (ph q) (D q)) : fB (24*q+2) (ph q) (D q) (18*q-2) (24*q+5) = 24*q+1 := by
  have h : ph q 0 (24*q+5) = 6*q+3 := by
      have h := (l31 q (by omega)).2
      exact (congrArg (ph q 0) (by omega)).trans (h.trans (by omega))
  exact fv_ar B h (by omega) (by omega) (by omega)

lemma o27 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q+2) (ph q) (D q)) : fB (24*q+2) (ph q) (D q) (18*q-1) (18*q+4) = 18*q+1 := by
  have h : ph q 1 (5) = 2 := by
      have h := (l21 q (by omega)).2.2
      exact (congrArg (ph q 1) (by omega)).trans (h.trans (by omega))
  exact fv_rr B h (by omega) (by omega) (by omega)

set_option maxHeartbeats 4000000 in
theorem hold (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q+2) (ph q) (D q)) : ∀ t ∈ T0, fB (24*q+2) (ph q) (D q) (L q t.1) (L q t.2.1) = L q t.2.2 :=
  List.forall_mem_cons.2 ⟨o0 q hq B,
  List.forall_mem_cons.2 ⟨o1 q hq B,
  List.forall_mem_cons.2 ⟨o2 q hq B,
  List.forall_mem_cons.2 ⟨o3 q hq B,
  List.forall_mem_cons.2 ⟨o4 q hq B,
  List.forall_mem_cons.2 ⟨o5 q hq B,
  List.forall_mem_cons.2 ⟨o6 q hq B,
  List.forall_mem_cons.2 ⟨o7 q hq B,
  List.forall_mem_cons.2 ⟨o8 q hq B,
  List.forall_mem_cons.2 ⟨o9 q hq B,
  List.forall_mem_cons.2 ⟨o10 q hq B,
  List.forall_mem_cons.2 ⟨o11 q hq B,
  List.forall_mem_cons.2 ⟨o12 q hq B,
  List.forall_mem_cons.2 ⟨o13 q hq B,
  List.forall_mem_cons.2 ⟨o14 q hq B,
  List.forall_mem_cons.2 ⟨o15 q hq B,
  List.forall_mem_cons.2 ⟨o16 q hq B,
  List.forall_mem_cons.2 ⟨o17 q hq B,
  List.forall_mem_cons.2 ⟨o18 q hq B,
  List.forall_mem_cons.2 ⟨o19 q hq B,
  List.forall_mem_cons.2 ⟨o20 q hq B,
  List.forall_mem_cons.2 ⟨o21 q hq B,
  List.forall_mem_cons.2 ⟨o22 q hq B,
  List.forall_mem_cons.2 ⟨o23 q hq B,
  List.forall_mem_cons.2 ⟨o24 q hq B,
  List.forall_mem_cons.2 ⟨o25 q hq B,
  List.forall_mem_cons.2 ⟨o26 q hq B,
  List.forall_mem_cons.2 ⟨o27 q hq B,
  List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
theorem hnew (q : ℕ) (hq : 7 ≤ q) : ∀ p ∈ new, ¬ GB (24*q+2) (L q p.1) (L q p.2) :=
  List.forall_mem_cons.2 ⟨show ¬ GB (24*q+2) (12*q-2) (12*q-1) by unfold GB; omega,
  List.forall_mem_cons.2 ⟨show ¬ GB (24*q+2) (12*q-1) (12*q-2) by unfold GB; omega,
  List.forall_mem_cons.2 ⟨show ¬ GB (24*q+2) (18*q-2) (18*q-1) by unfold GB; omega,
  List.forall_mem_cons.2 ⟨show ¬ GB (24*q+2) (18*q-1) (18*q-2) by unfold GB; omega,
  List.forall_mem_cons.2 ⟨show ¬ GB (24*q+2) (24*q) (24*q+1) by unfold GB; omega,
  List.forall_mem_cons.2 ⟨show ¬ GB (24*q+2) (24*q+1) (24*q) by unfold GB; omega,
  List.forall_mem_cons.2 ⟨show ¬ GB (24*q+2) (24*q+2) (24*q+3) by unfold GB; omega,
  List.forall_mem_cons.2 ⟨show ¬ GB (24*q+2) (24*q+2) (24*q+5) by unfold GB; omega,
  List.forall_mem_cons.2 ⟨show ¬ GB (24*q+2) (24*q+2) (24*q+6) by unfold GB; omega,
  List.forall_mem_cons.2 ⟨show ¬ GB (24*q+2) (24*q+3) (24*q+2) by unfold GB; omega,
  List.forall_mem_cons.2 ⟨show ¬ GB (24*q+2) (24*q+3) (24*q+4) by unfold GB; omega,
  List.forall_mem_cons.2 ⟨show ¬ GB (24*q+2) (24*q+4) (24*q+3) by unfold GB; omega,
  List.forall_mem_cons.2 ⟨show ¬ GB (24*q+2) (24*q+4) (24*q+5) by unfold GB; omega,
  List.forall_mem_cons.2 ⟨show ¬ GB (24*q+2) (24*q+5) (24*q+2) by unfold GB; omega,
  List.forall_mem_cons.2 ⟨show ¬ GB (24*q+2) (24*q+5) (24*q+4) by unfold GB; omega,
  List.forall_mem_cons.2 ⟨show ¬ GB (24*q+2) (24*q+5) (24*q+6) by unfold GB; omega,
  List.forall_mem_cons.2 ⟨show ¬ GB (24*q+2) (24*q+6) (24*q+2) by unfold GB; omega,
  List.forall_mem_cons.2 ⟨show ¬ GB (24*q+2) (24*q+6) (24*q+5) by unfold GB; omega,
  List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
theorem hL (q : ℕ) (hq : 7 ≤ q) : ∀ i, i + 1 < 26 → L q i < L q (i+1) := by
  intro i hi
  have : i < 25 := by omega
  interval_cases i
  · show 0 < 2; omega
  · show 2 < 2*q-10; omega
  · show 2*q-10 < 6*q-2; omega
  · show 6*q-2 < 6*q-1; omega
  · show 6*q-1 < 6*q+1; omega
  · show 6*q+1 < 10*q-1; omega
  · show 10*q-1 < 12*q-2; omega
  · show 12*q-2 < 12*q-1; omega
  · show 12*q-1 < 12*q; omega
  · show 12*q < 12*q+2; omega
  · show 12*q+2 < 14*q-7; omega
  · show 14*q-7 < 14*q-2; omega
  · show 14*q-2 < 14*q; omega
  · show 14*q < 18*q-2; omega
  · show 18*q-2 < 18*q-1; omega
  · show 18*q-1 < 18*q+1; omega
  · show 18*q+1 < 18*q+2; omega
  · show 18*q+2 < 18*q+4; omega
  · show 18*q+4 < 24*q; omega
  · show 24*q < 24*q+1; omega
  · show 24*q+1 < 24*q+2; omega
  · show 24*q+2 < 24*q+3; omega
  · show 24*q+3 < 24*q+4; omega
  · show 24*q+4 < 24*q+5; omega
  · show 24*q+5 < 24*q+6; omega

def pos (q x : ℕ) : ℕ :=
  if 18*q-1 ≤ x ∧ x ≤ 24*q then 0 + (24*q - x)
  else if 0 ≤ x ∧ x ≤ 12*q-2 then 6*q+2 + (12*q-2 - x)
  else if x = 24*q+1 then 18*q+1
  else if 12*q-1 ≤ x ∧ x ≤ 18*q-2 then 18*q+2 + (18*q-2 - x)
  else if x = 24*q+2 then 24*q+2
  else if x = 24*q+4 then 24*q+3
  else if x = 24*q+6 then 24*q+4
  else if x = 24*q+3 then 24*q+5
  else if x = 24*q+5 then 24*q+6
  else x

lemma pos_e0 (q : ℕ) (hq : 7 ≤ q) (x : ℕ) (h : 18*q-1 ≤ x ∧ x ≤ 24*q) : pos q x = 0 + (24*q - x) := by
  unfold pos
  rw [if_pos (by omega)]

lemma pos_e1 (q : ℕ) (hq : 7 ≤ q) (x : ℕ) (h : 0 ≤ x ∧ x ≤ 12*q-2) : pos q x = 6*q+2 + (12*q-2 - x) := by
  unfold pos
  iterate 1 rw [if_neg (by omega)]
  rw [if_pos (by omega)]

lemma pos_e2 (q : ℕ) (hq : 7 ≤ q) (x : ℕ) (h : x = 24*q+1) : pos q x = 18*q+1 := by
  unfold pos
  iterate 2 rw [if_neg (by omega)]
  rw [if_pos (by omega)]

lemma pos_e3 (q : ℕ) (hq : 7 ≤ q) (x : ℕ) (h : 12*q-1 ≤ x ∧ x ≤ 18*q-2) : pos q x = 18*q+2 + (18*q-2 - x) := by
  unfold pos
  iterate 3 rw [if_neg (by omega)]
  rw [if_pos (by omega)]

lemma pos_e4 (q : ℕ) (hq : 7 ≤ q) (x : ℕ) (h : x = 24*q+2) : pos q x = 24*q+2 := by
  unfold pos
  iterate 4 rw [if_neg (by omega)]
  rw [if_pos (by omega)]

lemma pos_e5 (q : ℕ) (hq : 7 ≤ q) (x : ℕ) (h : x = 24*q+4) : pos q x = 24*q+3 := by
  unfold pos
  iterate 5 rw [if_neg (by omega)]
  rw [if_pos (by omega)]

lemma pos_e6 (q : ℕ) (hq : 7 ≤ q) (x : ℕ) (h : x = 24*q+6) : pos q x = 24*q+4 := by
  unfold pos
  iterate 6 rw [if_neg (by omega)]
  rw [if_pos (by omega)]

lemma pos_e7 (q : ℕ) (hq : 7 ≤ q) (x : ℕ) (h : x = 24*q+3) : pos q x = 24*q+5 := by
  unfold pos
  iterate 7 rw [if_neg (by omega)]
  rw [if_pos (by omega)]

lemma pos_e8 (q : ℕ) (hq : 7 ≤ q) (x : ℕ) (h : x = 24*q+5) : pos q x = 24*q+6 := by
  unfold pos
  iterate 8 rw [if_neg (by omega)]
  rw [if_pos (by omega)]

lemma pos_c (q : ℕ) (hq : 7 ≤ q) (x : ℕ) (hx : x < 24*q+7) :
    (18*q-1 ≤ x ∧ x ≤ 24*q ∧ pos q x + x = 0 + (24*q)) ∨
    (0 ≤ x ∧ x ≤ 12*q-2 ∧ pos q x + x = 6*q+2 + (12*q-2)) ∨
    (x = 24*q+1 ∧ pos q x = 18*q+1) ∨
    (12*q-1 ≤ x ∧ x ≤ 18*q-2 ∧ pos q x + x = 18*q+2 + (18*q-2)) ∨
    (x = 24*q+2 ∧ pos q x = 24*q+2) ∨
    (x = 24*q+4 ∧ pos q x = 24*q+3) ∨
    (x = 24*q+6 ∧ pos q x = 24*q+4) ∨
    (x = 24*q+3 ∧ pos q x = 24*q+5) ∨
    (x = 24*q+5 ∧ pos q x = 24*q+6) := by
  rcases (show (18*q-1 ≤ x ∧ x ≤ 24*q) ∨ (0 ≤ x ∧ x ≤ 12*q-2) ∨ (x = 24*q+1) ∨ (12*q-1 ≤ x ∧ x ≤ 18*q-2) ∨ (x = 24*q+2) ∨ (x = 24*q+4) ∨ (x = 24*q+6) ∨ (x = 24*q+3) ∨ (x = 24*q+5) by omega) with h | h | h | h | h | h | h | h | h
  · have e := pos_e0 q hq x h
    exact Or.inl (by omega)
  · have e := pos_e1 q hq x h
    exact Or.inr (Or.inl (by omega))
  · have e := pos_e2 q hq x h
    exact Or.inr (Or.inr (Or.inl (by omega)))
  · have e := pos_e3 q hq x h
    exact Or.inr (Or.inr (Or.inr (Or.inl (by omega))))
  · have e := pos_e4 q hq x h
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))
  · have e := pos_e5 q hq x h
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))
  · have e := pos_e6 q hq x h
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))
  · have e := pos_e7 q hq x h
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))
  · have e := pos_e8 q hq x h
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ((by omega)))))))))

lemma pos_lt (q : ℕ) (hq : 7 ≤ q) : ∀ v < 24*q+7, pos q v < 24*q+7 := by
  intro v hv; rcases pos_c q hq v hv with c | c | c | c | c | c | c | c | c <;> omega

lemma pos_inj (q : ℕ) (hq : 7 ≤ q) : ∀ v < 24*q+7, ∀ u < 24*q+7, pos q v = pos q u → v = u := by
  intro v hv u hu; rcases pos_c q hq v hv with c | c | c | c | c | c | c | c | c <;> rcases pos_c q hq u hu with c' | c' | c' | c' | c' | c' | c' | c' | c' <;> omega

def NewP (q v u : ℕ) : Prop :=
  (v = 12*q-2 ∧ u = 12*q-1) ∨ (v = 12*q-1 ∧ u = 12*q-2) ∨ (v = 18*q-2 ∧ u = 18*q-1) ∨ (v = 18*q-1 ∧ u = 18*q-2) ∨ (v = 24*q ∧ u = 24*q+1) ∨ (v = 24*q+1 ∧ u = 24*q) ∨ (v = 24*q+2 ∧ u = 24*q+3) ∨ (v = 24*q+2 ∧ u = 24*q+5) ∨ (v = 24*q+2 ∧ u = 24*q+6) ∨ (v = 24*q+3 ∧ u = 24*q+2) ∨ (v = 24*q+3 ∧ u = 24*q+4) ∨ (v = 24*q+4 ∧ u = 24*q+3) ∨ (v = 24*q+4 ∧ u = 24*q+5) ∨ (v = 24*q+5 ∧ u = 24*q+2) ∨ (v = 24*q+5 ∧ u = 24*q+4) ∨ (v = 24*q+5 ∧ u = 24*q+6) ∨ (v = 24*q+6 ∧ u = 24*q+2) ∨ (v = 24*q+6 ∧ u = 24*q+5)

def DelP (q v u : ℕ) : Prop :=
  (v = 12*q-2 ∧ u = 18*q-1) ∨ (v = 12*q-1 ∧ u = 24*q+2) ∨ (v = 18*q-2 ∧ u = 24*q+1) ∨ (v = 18*q-1 ∧ u = 12*q-2) ∨ (v = 24*q+1 ∧ u = 18*q-2) ∨ (v = 24*q+2 ∧ u = 12*q-1)

set_option maxHeartbeats 4000000 in
lemma adj1 (q : ℕ) (hq : 7 ≤ q) : ∀ v < 24*q+7, ∀ u < 24*q+7, ((GB (24*q+2) v u ∧ ¬ DelP q v u) ∨ NewP q v u) ↔
    (pos q v ≠ pos q u ∧ pos q v + 1 ≠ pos q u ∧ pos q u + 1 ≠ pos q v) := by
  intro v hv u hu
  rcases pos_c q hq v hv with c | c | c | c | c | c | c | c | c <;> rcases pos_c q hq u hu with c' | c' | c' | c' | c' | c' | c' | c' | c'
  · exact iffA (by unfold NewP; rintro (h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h) <;> first | contradiction | omega) (by unfold DelP; rintro (h | h | h | h | h | h) <;> first | contradiction | omega) (by unfold GB; omega)
  · by_cases hD3 : (v = 18*q-1 ∧ u = 12*q-2)
    · exact iffD (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))) (by unfold NewP; rintro (h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h) <;> first | contradiction | omega) (by omega)
    exact iffA (by unfold NewP; rintro (h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h) <;> first | contradiction | omega) (by unfold DelP; rintro (h | h | h | h | h | h) <;> first | contradiction | omega) (by unfold GB; omega)
  · by_cases hN4 : (v = 24*q ∧ u = 24*q+1)
    · exact iffN (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))))) (by omega)
    exact iffA (by unfold NewP; rintro (h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h) <;> first | contradiction | omega) (by unfold DelP; rintro (h | h | h | h | h | h) <;> first | contradiction | omega) (by unfold GB; omega)
  · by_cases hN3 : (v = 18*q-1 ∧ u = 18*q-2)
    · exact iffN (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))) (by omega)
    exact iffA (by unfold NewP; rintro (h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h) <;> first | contradiction | omega) (by unfold DelP; rintro (h | h | h | h | h | h) <;> first | contradiction | omega) (by unfold GB; omega)
  · exact iffA (by unfold NewP; rintro (h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h) <;> first | contradiction | omega) (by unfold DelP; rintro (h | h | h | h | h | h) <;> first | contradiction | omega) (by unfold GB; omega)
  · exact iffA (by unfold NewP; rintro (h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h) <;> first | contradiction | omega) (by unfold DelP; rintro (h | h | h | h | h | h) <;> first | contradiction | omega) (by unfold GB; omega)
  · exact iffA (by unfold NewP; rintro (h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h) <;> first | contradiction | omega) (by unfold DelP; rintro (h | h | h | h | h | h) <;> first | contradiction | omega) (by unfold GB; omega)
  · exact iffA (by unfold NewP; rintro (h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h) <;> first | contradiction | omega) (by unfold DelP; rintro (h | h | h | h | h | h) <;> first | contradiction | omega) (by unfold GB; omega)
  · exact iffA (by unfold NewP; rintro (h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h) <;> first | contradiction | omega) (by unfold DelP; rintro (h | h | h | h | h | h) <;> first | contradiction | omega) (by unfold GB; omega)
  · by_cases hD0 : (v = 12*q-2 ∧ u = 18*q-1)
    · exact iffD (Or.inl ⟨by omega, by omega⟩) (by unfold NewP; rintro (h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h) <;> first | contradiction | omega) (by omega)
    exact iffA (by unfold NewP; rintro (h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h) <;> first | contradiction | omega) (by unfold DelP; rintro (h | h | h | h | h | h) <;> first | contradiction | omega) (by unfold GB; omega)
  · exact iffA (by unfold NewP; rintro (h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h) <;> first | contradiction | omega) (by unfold DelP; rintro (h | h | h | h | h | h) <;> first | contradiction | omega) (by unfold GB; omega)
  · exact iffA (by unfold NewP; rintro (h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h) <;> first | contradiction | omega) (by unfold DelP; rintro (h | h | h | h | h | h) <;> first | contradiction | omega) (by unfold GB; omega)
  · by_cases hN0 : (v = 12*q-2 ∧ u = 12*q-1)
    · exact iffN (Or.inl ⟨by omega, by omega⟩) (by omega)
    exact iffA (by unfold NewP; rintro (h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h) <;> first | contradiction | omega) (by unfold DelP; rintro (h | h | h | h | h | h) <;> first | contradiction | omega) (by unfold GB; omega)
  · exact iffA (by unfold NewP; rintro (h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h) <;> first | contradiction | omega) (by unfold DelP; rintro (h | h | h | h | h | h) <;> first | contradiction | omega) (by unfold GB; omega)
  · exact iffA (by unfold NewP; rintro (h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h) <;> first | contradiction | omega) (by unfold DelP; rintro (h | h | h | h | h | h) <;> first | contradiction | omega) (by unfold GB; omega)
  · exact iffA (by unfold NewP; rintro (h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h) <;> first | contradiction | omega) (by unfold DelP; rintro (h | h | h | h | h | h) <;> first | contradiction | omega) (by unfold GB; omega)
  · exact iffA (by unfold NewP; rintro (h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h) <;> first | contradiction | omega) (by unfold DelP; rintro (h | h | h | h | h | h) <;> first | contradiction | omega) (by unfold GB; omega)
  · exact iffA (by unfold NewP; rintro (h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h) <;> first | contradiction | omega) (by unfold DelP; rintro (h | h | h | h | h | h) <;> first | contradiction | omega) (by unfold GB; omega)
  · by_cases hN5 : (v = 24*q+1 ∧ u = 24*q)
    · exact iffN (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))))) (by omega)
    exact iffA (by unfold NewP; rintro (h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h) <;> first | contradiction | omega) (by unfold DelP; rintro (h | h | h | h | h | h) <;> first | contradiction | omega) (by unfold GB; omega)
  · exact iffA (by unfold NewP; rintro (h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h) <;> first | contradiction | omega) (by unfold DelP; rintro (h | h | h | h | h | h) <;> first | contradiction | omega) (by unfold GB; omega)
  · exact iffA (by unfold NewP; rintro (h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h) <;> first | contradiction | omega) (by unfold DelP; rintro (h | h | h | h | h | h) <;> first | contradiction | omega) (by unfold GB; omega)
  · by_cases hD4 : (v = 24*q+1 ∧ u = 18*q-2)
    · exact iffD (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))))) (by unfold NewP; rintro (h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h) <;> first | contradiction | omega) (by omega)
    exact iffA (by unfold NewP; rintro (h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h) <;> first | contradiction | omega) (by unfold DelP; rintro (h | h | h | h | h | h) <;> first | contradiction | omega) (by unfold GB; omega)
  · exact iffA (by unfold NewP; rintro (h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h) <;> first | contradiction | omega) (by unfold DelP; rintro (h | h | h | h | h | h) <;> first | contradiction | omega) (by unfold GB; omega)
  · exact iffA (by unfold NewP; rintro (h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h) <;> first | contradiction | omega) (by unfold DelP; rintro (h | h | h | h | h | h) <;> first | contradiction | omega) (by unfold GB; omega)
  · exact iffA (by unfold NewP; rintro (h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h) <;> first | contradiction | omega) (by unfold DelP; rintro (h | h | h | h | h | h) <;> first | contradiction | omega) (by unfold GB; omega)
  · exact iffA (by unfold NewP; rintro (h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h) <;> first | contradiction | omega) (by unfold DelP; rintro (h | h | h | h | h | h) <;> first | contradiction | omega) (by unfold GB; omega)
  · exact iffA (by unfold NewP; rintro (h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h) <;> first | contradiction | omega) (by unfold DelP; rintro (h | h | h | h | h | h) <;> first | contradiction | omega) (by unfold GB; omega)
  · by_cases hN2 : (v = 18*q-2 ∧ u = 18*q-1)
    · exact iffN (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))) (by omega)
    exact iffA (by unfold NewP; rintro (h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h) <;> first | contradiction | omega) (by unfold DelP; rintro (h | h | h | h | h | h) <;> first | contradiction | omega) (by unfold GB; omega)
  · by_cases hN1 : (v = 12*q-1 ∧ u = 12*q-2)
    · exact iffN (Or.inr (Or.inl ⟨by omega, by omega⟩)) (by omega)
    exact iffA (by unfold NewP; rintro (h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h) <;> first | contradiction | omega) (by unfold DelP; rintro (h | h | h | h | h | h) <;> first | contradiction | omega) (by unfold GB; omega)
  · by_cases hD2 : (v = 18*q-2 ∧ u = 24*q+1)
    · exact iffD (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))) (by unfold NewP; rintro (h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h) <;> first | contradiction | omega) (by omega)
    exact iffA (by unfold NewP; rintro (h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h) <;> first | contradiction | omega) (by unfold DelP; rintro (h | h | h | h | h | h) <;> first | contradiction | omega) (by unfold GB; omega)
  · exact iffA (by unfold NewP; rintro (h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h) <;> first | contradiction | omega) (by unfold DelP; rintro (h | h | h | h | h | h) <;> first | contradiction | omega) (by unfold GB; omega)
  · by_cases hD1 : (v = 12*q-1 ∧ u = 24*q+2)
    · exact iffD (Or.inr (Or.inl ⟨by omega, by omega⟩)) (by unfold NewP; rintro (h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h) <;> first | contradiction | omega) (by omega)
    exact iffA (by unfold NewP; rintro (h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h) <;> first | contradiction | omega) (by unfold DelP; rintro (h | h | h | h | h | h) <;> first | contradiction | omega) (by unfold GB; omega)
  · exact iffA (by unfold NewP; rintro (h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h) <;> first | contradiction | omega) (by unfold DelP; rintro (h | h | h | h | h | h) <;> first | contradiction | omega) (by unfold GB; omega)
  · exact iffA (by unfold NewP; rintro (h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h) <;> first | contradiction | omega) (by unfold DelP; rintro (h | h | h | h | h | h) <;> first | contradiction | omega) (by unfold GB; omega)
  · exact iffA (by unfold NewP; rintro (h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h) <;> first | contradiction | omega) (by unfold DelP; rintro (h | h | h | h | h | h) <;> first | contradiction | omega) (by unfold GB; omega)
  · exact iffA (by unfold NewP; rintro (h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h) <;> first | contradiction | omega) (by unfold DelP; rintro (h | h | h | h | h | h) <;> first | contradiction | omega) (by unfold GB; omega)
  · exact iffA (by unfold NewP; rintro (h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h) <;> first | contradiction | omega) (by unfold DelP; rintro (h | h | h | h | h | h) <;> first | contradiction | omega) (by unfold GB; omega)
  · exact iffA (by unfold NewP; rintro (h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h) <;> first | contradiction | omega) (by unfold DelP; rintro (h | h | h | h | h | h) <;> first | contradiction | omega) (by unfold GB; omega)
  · exact iffA (by unfold NewP; rintro (h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h) <;> first | contradiction | omega) (by unfold DelP; rintro (h | h | h | h | h | h) <;> first | contradiction | omega) (by unfold GB; omega)
  · by_cases hD5 : (v = 24*q+2 ∧ u = 12*q-1)
    · exact iffD (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨by omega, by omega⟩)))))) (by unfold NewP; rintro (h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h) <;> first | contradiction | omega) (by omega)
    exact iffA (by unfold NewP; rintro (h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h) <;> first | contradiction | omega) (by unfold DelP; rintro (h | h | h | h | h | h) <;> first | contradiction | omega) (by unfold GB; omega)
  · exact iffA (by unfold NewP; rintro (h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h) <;> first | contradiction | omega) (by unfold DelP; rintro (h | h | h | h | h | h) <;> first | contradiction | omega) (by unfold GB; omega)
  · exact iffA (by unfold NewP; rintro (h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h) <;> first | contradiction | omega) (by unfold DelP; rintro (h | h | h | h | h | h) <;> first | contradiction | omega) (by unfold GB; omega)
  · by_cases hN8 : (v = 24*q+2 ∧ u = 24*q+6)
    · exact iffN (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))))))))) (by omega)
    exact iffA (by unfold NewP; rintro (h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h) <;> first | contradiction | omega) (by unfold DelP; rintro (h | h | h | h | h | h) <;> first | contradiction | omega) (by unfold GB; omega)
  · by_cases hN6 : (v = 24*q+2 ∧ u = 24*q+3)
    · exact iffN (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))))))) (by omega)
    exact iffA (by unfold NewP; rintro (h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h) <;> first | contradiction | omega) (by unfold DelP; rintro (h | h | h | h | h | h) <;> first | contradiction | omega) (by unfold GB; omega)
  · by_cases hN7 : (v = 24*q+2 ∧ u = 24*q+5)
    · exact iffN (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))))))) (by omega)
    exact iffA (by unfold NewP; rintro (h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h) <;> first | contradiction | omega) (by unfold DelP; rintro (h | h | h | h | h | h) <;> first | contradiction | omega) (by unfold GB; omega)
  · exact iffA (by unfold NewP; rintro (h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h) <;> first | contradiction | omega) (by unfold DelP; rintro (h | h | h | h | h | h) <;> first | contradiction | omega) (by unfold GB; omega)
  · exact iffA (by unfold NewP; rintro (h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h) <;> first | contradiction | omega) (by unfold DelP; rintro (h | h | h | h | h | h) <;> first | contradiction | omega) (by unfold GB; omega)
  · exact iffA (by unfold NewP; rintro (h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h) <;> first | contradiction | omega) (by unfold DelP; rintro (h | h | h | h | h | h) <;> first | contradiction | omega) (by unfold GB; omega)
  · exact iffA (by unfold NewP; rintro (h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h) <;> first | contradiction | omega) (by unfold DelP; rintro (h | h | h | h | h | h) <;> first | contradiction | omega) (by unfold GB; omega)
  · exact iffA (by unfold NewP; rintro (h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h) <;> first | contradiction | omega) (by unfold DelP; rintro (h | h | h | h | h | h) <;> first | contradiction | omega) (by unfold GB; omega)
  · exact iffA (by unfold NewP; rintro (h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h) <;> first | contradiction | omega) (by unfold DelP; rintro (h | h | h | h | h | h) <;> first | contradiction | omega) (by unfold GB; omega)
  · exact iffA (by unfold NewP; rintro (h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h) <;> first | contradiction | omega) (by unfold DelP; rintro (h | h | h | h | h | h) <;> first | contradiction | omega) (by unfold GB; omega)
  · by_cases hN11 : (v = 24*q+4 ∧ u = 24*q+3)
    · exact iffN (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))))))))))) (by omega)
    exact iffA (by unfold NewP; rintro (h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h) <;> first | contradiction | omega) (by unfold DelP; rintro (h | h | h | h | h | h) <;> first | contradiction | omega) (by unfold GB; omega)
  · by_cases hN12 : (v = 24*q+4 ∧ u = 24*q+5)
    · exact iffN (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))))))))))))) (by omega)
    exact iffA (by unfold NewP; rintro (h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h) <;> first | contradiction | omega) (by unfold DelP; rintro (h | h | h | h | h | h) <;> first | contradiction | omega) (by unfold GB; omega)
  · exact iffA (by unfold NewP; rintro (h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h) <;> first | contradiction | omega) (by unfold DelP; rintro (h | h | h | h | h | h) <;> first | contradiction | omega) (by unfold GB; omega)
  · exact iffA (by unfold NewP; rintro (h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h) <;> first | contradiction | omega) (by unfold DelP; rintro (h | h | h | h | h | h) <;> first | contradiction | omega) (by unfold GB; omega)
  · exact iffA (by unfold NewP; rintro (h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h) <;> first | contradiction | omega) (by unfold DelP; rintro (h | h | h | h | h | h) <;> first | contradiction | omega) (by unfold GB; omega)
  · exact iffA (by unfold NewP; rintro (h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h) <;> first | contradiction | omega) (by unfold DelP; rintro (h | h | h | h | h | h) <;> first | contradiction | omega) (by unfold GB; omega)
  · by_cases hN16 : (v = 24*q+6 ∧ u = 24*q+2)
    · exact iffN (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))))))))))))))))) (by omega)
    exact iffA (by unfold NewP; rintro (h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h) <;> first | contradiction | omega) (by unfold DelP; rintro (h | h | h | h | h | h) <;> first | contradiction | omega) (by unfold GB; omega)
  · exact iffA (by unfold NewP; rintro (h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h) <;> first | contradiction | omega) (by unfold DelP; rintro (h | h | h | h | h | h) <;> first | contradiction | omega) (by unfold GB; omega)
  · exact iffA (by unfold NewP; rintro (h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h) <;> first | contradiction | omega) (by unfold DelP; rintro (h | h | h | h | h | h) <;> first | contradiction | omega) (by unfold GB; omega)
  · exact iffA (by unfold NewP; rintro (h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h) <;> first | contradiction | omega) (by unfold DelP; rintro (h | h | h | h | h | h) <;> first | contradiction | omega) (by unfold GB; omega)
  · by_cases hN17 : (v = 24*q+6 ∧ u = 24*q+5)
    · exact iffN (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨by omega, by omega⟩)))))))))))))))))) (by omega)
    exact iffA (by unfold NewP; rintro (h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h) <;> first | contradiction | omega) (by unfold DelP; rintro (h | h | h | h | h | h) <;> first | contradiction | omega) (by unfold GB; omega)
  · exact iffA (by unfold NewP; rintro (h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h) <;> first | contradiction | omega) (by unfold DelP; rintro (h | h | h | h | h | h) <;> first | contradiction | omega) (by unfold GB; omega)
  · exact iffA (by unfold NewP; rintro (h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h) <;> first | contradiction | omega) (by unfold DelP; rintro (h | h | h | h | h | h) <;> first | contradiction | omega) (by unfold GB; omega)
  · exact iffA (by unfold NewP; rintro (h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h) <;> first | contradiction | omega) (by unfold DelP; rintro (h | h | h | h | h | h) <;> first | contradiction | omega) (by unfold GB; omega)
  · exact iffA (by unfold NewP; rintro (h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h) <;> first | contradiction | omega) (by unfold DelP; rintro (h | h | h | h | h | h) <;> first | contradiction | omega) (by unfold GB; omega)
  · by_cases hN9 : (v = 24*q+3 ∧ u = 24*q+2)
    · exact iffN (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))))))))) (by omega)
    exact iffA (by unfold NewP; rintro (h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h) <;> first | contradiction | omega) (by unfold DelP; rintro (h | h | h | h | h | h) <;> first | contradiction | omega) (by unfold GB; omega)
  · by_cases hN10 : (v = 24*q+3 ∧ u = 24*q+4)
    · exact iffN (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))))))))))) (by omega)
    exact iffA (by unfold NewP; rintro (h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h) <;> first | contradiction | omega) (by unfold DelP; rintro (h | h | h | h | h | h) <;> first | contradiction | omega) (by unfold GB; omega)
  · exact iffA (by unfold NewP; rintro (h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h) <;> first | contradiction | omega) (by unfold DelP; rintro (h | h | h | h | h | h) <;> first | contradiction | omega) (by unfold GB; omega)
  · exact iffA (by unfold NewP; rintro (h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h) <;> first | contradiction | omega) (by unfold DelP; rintro (h | h | h | h | h | h) <;> first | contradiction | omega) (by unfold GB; omega)
  · exact iffA (by unfold NewP; rintro (h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h) <;> first | contradiction | omega) (by unfold DelP; rintro (h | h | h | h | h | h) <;> first | contradiction | omega) (by unfold GB; omega)
  · exact iffA (by unfold NewP; rintro (h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h) <;> first | contradiction | omega) (by unfold DelP; rintro (h | h | h | h | h | h) <;> first | contradiction | omega) (by unfold GB; omega)
  · exact iffA (by unfold NewP; rintro (h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h) <;> first | contradiction | omega) (by unfold DelP; rintro (h | h | h | h | h | h) <;> first | contradiction | omega) (by unfold GB; omega)
  · exact iffA (by unfold NewP; rintro (h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h) <;> first | contradiction | omega) (by unfold DelP; rintro (h | h | h | h | h | h) <;> first | contradiction | omega) (by unfold GB; omega)
  · exact iffA (by unfold NewP; rintro (h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h) <;> first | contradiction | omega) (by unfold DelP; rintro (h | h | h | h | h | h) <;> first | contradiction | omega) (by unfold GB; omega)
  · by_cases hN13 : (v = 24*q+5 ∧ u = 24*q+2)
    · exact iffN (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))))))))))))) (by omega)
    exact iffA (by unfold NewP; rintro (h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h) <;> first | contradiction | omega) (by unfold DelP; rintro (h | h | h | h | h | h) <;> first | contradiction | omega) (by unfold GB; omega)
  · by_cases hN14 : (v = 24*q+5 ∧ u = 24*q+4)
    · exact iffN (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))))))))))))))) (by omega)
    exact iffA (by unfold NewP; rintro (h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h) <;> first | contradiction | omega) (by unfold DelP; rintro (h | h | h | h | h | h) <;> first | contradiction | omega) (by unfold GB; omega)
  · by_cases hN15 : (v = 24*q+5 ∧ u = 24*q+6)
    · exact iffN (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))))))))))))))) (by omega)
    exact iffA (by unfold NewP; rintro (h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h) <;> first | contradiction | omega) (by unfold DelP; rintro (h | h | h | h | h | h) <;> first | contradiction | omega) (by unfold GB; omega)
  · exact iffA (by unfold NewP; rintro (h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h) <;> first | contradiction | omega) (by unfold DelP; rintro (h | h | h | h | h | h) <;> first | contradiction | omega) (by unfold GB; omega)
  · exact iffA (by unfold NewP; rintro (h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h) <;> first | contradiction | omega) (by unfold DelP; rintro (h | h | h | h | h | h) <;> first | contradiction | omega) (by unfold GB; omega)

lemma hadj (q : ℕ) (hq : 7 ≤ q) : ∀ v < 24*q+7, ∀ u < 24*q+7, (((GB (24*q+2) v u ∧ ∀ p ∈ del, ¬ (v = L q p.1 ∧ u = L q p.2)) ∨
      ∃ p ∈ new, v = L q p.1 ∧ u = L q p.2) ↔ (pos q v ≠ pos q u ∧ pos q v + 1 ≠ pos q u ∧ pos q u + 1 ≠ pos q v)) := by
  intro v hv u hu
  rw [← adj1 q hq v hv u hu]
  simp only [del, new, NewP, DelP, not_or, List.forall_mem_cons, List.exists_mem_cons_iff, List.not_mem_nil, false_and, exists_false, or_false,
    IsEmpty.forall_iff, implies_true, and_true, L]

set_option maxHeartbeats 4000000 in
theorem result (q : ℕ) (hq : 7 ≤ q) : ∃ τ : Fin (24*q+2+5) → Perm (Fin (24*q+2+5)),
    TriRot (fun i j => i ≠ j ∧ i.val + 1 ≠ j.val ∧ j.val + 1 ≠ i.val) τ := by
  have B := bas q (by omega)
  refine asm B 26 (L q) (by omega) (hL q hq) (show 24*q+6 < 24*q+2 + 5 by omega) T0 T1 new del ck (hold q hq B) (hnew q hq)
    0 25 5 16 4 21 24 (by omega) (show 0 < 24*q+2 by omega) (by decide +kernel) (by decide)
    (24*q+6) (6*q+1) (18*q+1) (6*q-1) (24*q+2) (24*q+5) ?_ (by unfold dom; omega) (by unfold dom; omega) (by omega)
    ?_ os fc (pos q) (pos_lt q hq) (pos_inj q hq) (hadj q hq)
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · show 24*q+6 = dc (24*q+2) (0) _; unfold dc up; split_ifs <;> omega
    · show 6*q+1 = dc (24*q+2) (0) _; unfold dc up; split_ifs <;> omega
    · show 18*q+1 = dc (24*q+2) (0) _; unfold dc up; split_ifs <;> omega
    · show 6*q-1 = dc (24*q+2) (0) _; unfold dc up; split_ifs <;> omega
    · show 24*q+2 = dc (24*q+2) (0) _; unfold dc up; split_ifs <;> omega
    · show 24*q+5 = dc (24*q+2) (0) _; unfold dc up; split_ifs <;> omega
  · intro R hR st r1 r2 r3
    exact connH q (by omega) R hR st r1 r2 r3

end CycSeven.A
end

section
open Equiv
namespace CycSeven

/-- Neighbours along the numbering, but for the two steps after `b1` and `b2`, are the missing edges. -/
def Br (b1 b2 i j : ℕ) : Prop := i ≠ j ∧ (i + 1 = j → i = b1 ∨ i = b2) ∧ (j + 1 = i → j = b1 ∨ j = b2)

/-- `f x`, with `x` evaluated first. -/
def fc (x : ℕ) (f : ℕ → Bool) : Bool := Nat.rec (f 0) (fun k _ => f (k+1)) x
lemma fc_eq (x : ℕ) (f : ℕ → Bool) : fc x f = f x := by cases x <;> rfl
lemma Br_symm {b1 b2 v u : ℕ} (h : Br b1 b2 v u) : Br b1 b2 u v := by unfold Br at *; omega

def nxt {n : ℕ} (l : List (Fin n)) (u : Fin n) : Fin n := l.getD ((l.idxOf u + 1) % l.length) u

theorem formPerm_nxt {n : ℕ} (l : List (Fin n)) (hl : l.Nodup) (u : Fin n) (hu : u ∈ l) :
    l.formPerm u = nxt l u := by
  have hi := List.idxOf_lt_length_of_mem hu
  have h := List.formPerm_apply_getElem l hl (l.idxOf u) hi
  rw [List.getElem_idxOf] at h
  rw [h, nxt, List.getD_eq_getElem]

theorem triRot_of_table (n b1 b2 : ℕ) (T : Fin n → List (Fin n))
    (nd : ∀ v, (T v).Nodup ∧ 2 ≤ (T v).length)
    (mem : ∀ v u, u ∈ T v ↔ Br b1 b2 v.val u.val)
    (tri : ∀ v, ∀ u ∈ T v, nxt (T (nxt (T v) u)) v = u) :
    TriRot (fun i j : Fin n => Br b1 b2 i.val j.val) (fun v => (T v).formPerm) := by
  have hs : ∀ v u, (T v).formPerm u ≠ u ↔ u ∈ T v := by
    intro v u
    rw [← Equiv.Perm.mem_support, List.support_formPerm_of_nodup _ (nd v).1, List.mem_toFinset]
    intro x hx
    have := (nd v).2
    simp [hx] at this
  refine ⟨fun v => List.isCycle_formPerm (nd v).1 (nd v).2, fun v u => ?_, fun u v h => ?_⟩
  · rw [hs, mem]
  · have hu : u ∈ T v := (mem v u).2 (Br_symm h)
    have hw : nxt (T v) u ∈ T v := by
      rw [← formPerm_nxt _ (nd v).1 _ hu]
      exact (hs v _).1 (fun e => (hs v u).2 hu ((T v).formPerm.injective e))
    have hv : v ∈ T (nxt (T v) u) := by
      rw [mem] at hw ⊢; exact Br_symm hw
    show (T ((T v).formPerm u)).formPerm v = u
    rw [formPerm_nxt _ (nd v).1 _ hu, formPerm_nxt _ (nd _).1 _ hv]
    exact tri v u hu

/-! Checks on tables of natural numbers, cheap for the kernel. -/
def ix (k : ℕ) : List ℕ → ℕ
  | [] => 0
  | a :: l => bif Nat.beq a k then 0 else ix k l + 1
def nodB : List ℕ → Bool
  | [] => true
  | a :: l => l.all (fun b => !Nat.beq a b) && nodB l
def adB (b1 b2 v u : ℕ) : Bool := !Nat.beq v u && ((!Nat.beq (v+1) u || (Nat.beq v b1 || Nat.beq v b2)) && (!Nat.beq (u+1) v || (Nat.beq u b1 || Nat.beq u b2)))
def nxN (l : List ℕ) (k : ℕ) : ℕ := l.getD ((ix k l + 1) % l.length) k
def rowOK (n b1 b2 : ℕ) (d : List (List ℕ)) (v : ℕ) : Bool :=
  nodB (d.getD v []) && (Nat.ble 2 (d.getD v []).length && ((d.getD v []).all (fun u => Nat.blt u n && adB b1 b2 v u) &&
    (Nat.ble ((List.range n).filter (adB b1 b2 v)).length (d.getD v []).length &&
      (d.getD v []).all (fun u => Nat.beq (nxN (d.getD (nxN (d.getD v []) u) []) v) u))))

lemma nodB_ok (l : List ℕ) (h : nodB l = true) : l.Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a l ih =>
    simp only [nodB, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at h
    refine List.nodup_cons.2 ⟨fun m => ?_, ih h.2⟩
    have := h.1 a m
    simp at this

lemma adB_iff (b1 b2 v u : ℕ) : adB b1 b2 v u = true ↔ Br b1 b2 v u := by
  unfold Br
  simp only [adB, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', ← Bool.not_eq_true, Nat.beq_eq]
  omega

lemma ix_map (n : ℕ) [NeZero n] (k : ℕ) (hk : k < n) (l : List ℕ) (hl : ∀ x ∈ l, x < n) :
    (l.map (Fin.ofNat n)).idxOf (Fin.ofNat n k) = ix k l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have ha := hl a List.mem_cons_self
    rw [List.map_cons, List.idxOf_cons, ih (fun x hx => hl x (List.mem_cons_of_mem _ hx)), ix]
    by_cases c : a = k
    · subst c; simp
    · have h1 : Fin.ofNat n a ≠ Fin.ofNat n k := by
        intro e
        have := congrArg Fin.val e
        simp only [Fin.val_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hk] at this
        exact c this
      have h2 : Nat.beq a k = false := by
        rw [← Bool.not_eq_true, Nat.beq_eq]; exact c
      rw [h2, beq_eq_false_iff_ne.2 h1]

lemma nxt_map (n : ℕ) [NeZero n] (k : ℕ) (hk : k < n) (l : List ℕ) (hl : ∀ x ∈ l, x < n) :
    nxt (l.map (Fin.ofNat n)) (Fin.ofNat n k) = Fin.ofNat n (nxN l k) := by
  unfold nxt nxN
  rw [ix_map n k hk l hl, List.length_map, List.getD_map]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- A table of numbers all of whose rows pass `rowOK` is a triangular rotation of the path complement. -/
theorem table_nat (n b1 b2 : ℕ) [NeZero n] (d : List (List ℕ)) (h : ∀ v < n, rowOK n b1 b2 d v = true) :
    ∃ τ : Fin n → Perm (Fin n), TriRot (fun i j => Br b1 b2 i.val j.val) τ := by
  have H : ∀ v : Fin n, (d.getD v.val []).Nodup ∧ 2 ≤ (d.getD v.val []).length ∧
      (∀ u ∈ d.getD v.val [], u < n ∧ Br b1 b2 v.val u) ∧
      ((List.range n).filter (adB b1 b2 v)).length ≤ (d.getD v.val []).length ∧
      (∀ u ∈ d.getD v.val [], nxN (d.getD (nxN (d.getD v.val []) u) []) v.val = u) := by
    intro v
    have := h v.val v.isLt
    simp only [rowOK, Bool.and_eq_true, List.all_eq_true, adB_iff, Nat.beq_eq, Nat.ble_eq, Nat.blt_eq] at this
    exact ⟨nodB_ok _ this.1, this.2.1, this.2.2.1, this.2.2.2.1, this.2.2.2.2⟩
  have val : ∀ k < n, (Fin.ofNat n k).val = k := fun k hk => Nat.mod_eq_of_lt hk
  have mm : ∀ v u : Fin n, u ∈ (d.getD v.val []).map (Fin.ofNat n) ↔ u.val ∈ d.getD v.val [] := by
    intro v u
    rw [List.mem_map]
    constructor
    · rintro ⟨k, hk, rfl⟩; rw [val k ((H v).2.2.1 k hk).1]; exact hk
    · intro hu; exact ⟨u.val, hu, Fin.ext (val _ u.isLt)⟩
  refine ⟨_, triRot_of_table n b1 b2 (fun v => (d.getD v.val []).map (Fin.ofNat n)) ?_ ?_ ?_⟩
  · intro v
    refine ⟨List.Nodup.map_on ?_ (H v).1, by rw [List.length_map]; exact (H v).2.1⟩
    intro x hx y hy e
    have := congrArg Fin.val e
    rwa [val x ((H v).2.2.1 x hx).1, val y ((H v).2.2.1 y hy).1] at this
  · intro v u
    rw [mm]
    constructor
    · intro hu
      exact ((H v).2.2.1 _ hu).2
    · intro a
      have s : d.getD v.val [] ⊆ (List.range n).filter (adB b1 b2 v) := by
        intro x hx
        rw [List.mem_filter, List.mem_range, adB_iff]
        exact (H v).2.2.1 x hx
      have p := (List.Nodup.subperm (H v).1 s).perm_of_length_le (H v).2.2.2.1
      rw [p.mem_iff, List.mem_filter, List.mem_range, adB_iff]
      exact ⟨u.isLt, a⟩
  · intro v u hu
    have hu' := (mm v u).1 hu
    have e : u = Fin.ofNat n u.val := Fin.ext (val _ u.isLt).symm
    have ev : v = Fin.ofNat n v.val := Fin.ext (val _ v.isLt).symm
    have b := fun x hx => ((H v).2.2.1 x hx).1
    have w : nxN (d.getD v.val []) u.val < n := by
      have pos : 0 < (d.getD v.val []).length := by have := (H v).2.1; omega
      unfold nxN
      rw [List.getD_eq_getElem _ _ (Nat.mod_lt _ pos)]
      exact b _ (List.getElem_mem _)
    show nxt ((d.getD (nxt ((d.getD v.val []).map (Fin.ofNat n)) u).val []).map (Fin.ofNat n)) v = u
    have e1 : nxt ((d.getD v.val []).map (Fin.ofNat n)) u = Fin.ofNat n (nxN (d.getD v.val []) u.val) := by
      conv_lhs => rw [e]
      exact nxt_map n _ u.isLt _ b
    rw [e1, val _ w]
    have b2 := fun x hx => ((H ⟨_, w⟩).2.2.1 x hx).1
    have nm := nxt_map n _ v.isLt _ b2
    rw [← ev] at nm
    refine nm.trans (Eq.trans (congrArg (Fin.ofNat n) ?_) e.symm)
    exact (H v).2.2.2.2 _ hu'

/-! Fixed sizes: the kernel checks the whole table. A row is one number, the vertex after `u` is its digit `u` in base 256. -/
def dig (R u : ℕ) : ℕ := Nat.mod (Nat.shiftRight R (Nat.mul 8 u)) 256
/-- Row `w`; `G` holds the rows in groups of 16. -/
def gr (G : List ℕ) (w : ℕ) : ℕ := Nat.mod (Nat.shiftRight (List.rec (fun _ => 0) (fun a _ ih k => Nat.rec a (fun k _ => ih k) k) G (Nat.div w 16)) (Nat.mul 2048 (Nat.mod w 16))) (Nat.pow 2 2048)
/-- The neighbours of `v` as a set of bits, and their number. -/
def nb (n b1 b2 v : ℕ) : ℕ := (2^n-1) ^^^ ((1 <<< v) ^^^ ((bif Nat.beq v b1 || (Nat.beq v b2 || Nat.ble n (v+1)) then 0 else 1 <<< (v+1)) ^^^
  (bif Nat.beq v 0 || (Nat.beq v (b1+1) || Nat.beq v (b2+1)) then 0 else 1 <<< (v-1))))
def dn (n b1 b2 v : ℕ) : ℕ := n - 1 - (bif Nat.beq v b1 || (Nat.beq v b2 || Nat.ble n (v+1)) then 0 else 1) -
  (bif Nat.beq v 0 || (Nat.beq v (b1+1) || Nat.beq v (b2+1)) then 0 else 1)
def go (G : List ℕ) (R v s M k : ℕ) : ℕ → ℕ → Bool :=
  Nat.rec (fun u a => Nat.beq u s && Nat.beq a M) (fun _ ih u a => Nat.beq (Nat.mod (Nat.shiftRight a u) 2) 0 && fc (dig R u) fun w =>
      Nat.beq (dig (gr G w) v) u && fc (Nat.lor a (Nat.shiftLeft 1 u)) fun a' => ih w a') k
def rowF (n b1 b2 : ℕ) (G : List ℕ) (v : ℕ) : Bool :=
  fc (dn n b1 b2 v) fun d => fc (gr G v) fun R => fc ((v+2)%n) fun s => fc (nb n b1 b2 v) fun M =>
    Nat.ble 2 d && go G R v s M d s 0
def walk (R : ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | k+1, u => u :: walk R k (dig R u)

lemma walk_len (R k u : ℕ) : (walk R k u).length = k := by
  induction k generalizing u with
  | zero => rfl
  | succ k ih => simp [walk, ih]

lemma walk_get (R k u i : ℕ) (h : i < k) : (walk R k u).getD i 0 = (dig R)^[i] u := by
  induction k generalizing u i with
  | zero => omega
  | succ k ih =>
    cases i with
    | zero => rfl
    | succ i => simpa [walk, Function.iterate_succ_apply] using ih (dig R u) i (by omega)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
lemma go_ok (G : List ℕ) (R v s M : ℕ) : ∀ k u a, go G R v s M k u a = true →
    (dig R)^[k] u = s ∧ (walk R k u).Nodup ∧ (∀ x ∈ walk R k u, dig (gr G (dig R x)) v = x ∧ a.testBit x = false) ∧
      ∀ x, M.testBit x = true ↔ a.testBit x = true ∨ x ∈ walk R k u := by
  intro k
  induction k with
  | zero =>
    intro u a h
    have h : (Nat.beq u s && Nat.beq a M) = true := h
    rw [Bool.and_eq_true, Nat.beq_eq, Nat.beq_eq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨rfl, List.nodup_nil, by simp [walk], by simp [walk]⟩
  | succ k ih =>
    intro u a h
    have h : (Nat.beq ((a >>> u)%2) 0 && fc (dig R u) fun w =>
      Nat.beq (dig (gr G w) v) u && fc (a ||| (1 <<< u)) fun a' => go G R v s M k w a') = true := h
    simp only [fc_eq, Bool.and_eq_true, Nat.beq_eq] at h
    obtain ⟨h3, h4, h5⟩ := h
    obtain ⟨i1, i2, i3, i4⟩ := ih _ _ h5
    have bt : a.testBit u = false := by
      rw [Nat.testBit_eq_decide_div_mod_eq, ← Nat.shiftRight_eq_div_pow, h3]; rfl
    refine ⟨by rw [Function.iterate_succ_apply]; exact i1, List.nodup_cons.2 ⟨fun m => ?_, i2⟩, fun x hx => ?_, fun x => ?_⟩
    · have := (i3 u m).2
      simp [Nat.testBit_or, Nat.shiftLeft_eq, Nat.testBit_two_pow] at this
    · rcases List.mem_cons.1 hx with rfl | hx
      · exact ⟨h4, bt⟩
      · refine ⟨(i3 x hx).1, ?_⟩
        have := (i3 x hx).2
        rw [Nat.testBit_or, Bool.or_eq_false_iff] at this
        exact this.1
    · rw [i4, Nat.testBit_or, Bool.or_eq_true, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow, decide_eq_true_eq]
      show _ ↔ _ ∨ x ∈ u :: walk R k (dig R u)
      rw [List.mem_cons, eq_comm (a := u), or_assoc]

lemma nb_ok {n b1 b2 v : ℕ} (hv : v < n) (x : ℕ) : (nb n b1 b2 v).testBit x = true ↔ x < n ∧ Br b1 b2 v x := by
  have e : ∀ (c : Bool) (y : ℕ), (bif c then 0 else 1 <<< y).testBit x = (!c && decide (y = x)) := by
    intro c y; cases c <;> simp [Nat.shiftLeft_eq, Nat.testBit_two_pow]
  have b1' : (Nat.beq v b1 || (Nat.beq v b2 || Nat.ble n (v+1))) = decide (v = b1 ∨ v = b2 ∨ n ≤ v+1) := by
    rw [Bool.eq_iff_iff, Bool.or_eq_true, Bool.or_eq_true, Nat.beq_eq, Nat.beq_eq, Nat.ble_eq, decide_eq_true_eq]
  have b2' : (Nat.beq v 0 || (Nat.beq v (b1+1) || Nat.beq v (b2+1))) = decide (v = 0 ∨ v = b1+1 ∨ v = b2+1) := by
    rw [Bool.eq_iff_iff, Bool.or_eq_true, Bool.or_eq_true, Nat.beq_eq, Nat.beq_eq, Nat.beq_eq, decide_eq_true_eq]
  have f0 : (1 <<< v).testBit x = decide (v = x) := by rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]
  unfold nb Br
  rw [Nat.testBit_xor, Nat.testBit_xor, Nat.testBit_xor, Nat.testBit_two_pow_sub_one, f0, e, e, b1', b2']
  by_cases h1 : x < n <;> by_cases h2 : v = x <;> by_cases h3 : v + 1 = x <;> by_cases h4 : v - 1 = x <;>
    by_cases h5 : v = b1 ∨ v = b2 ∨ n ≤ v+1 <;> by_cases h6 : v = 0 ∨ v = b1+1 ∨ v = b2+1 <;>
    (first | rw [decide_eq_true h1] | rw [decide_eq_false h1]) <;> (first | rw [decide_eq_true h2] | rw [decide_eq_false h2]) <;>
    (first | rw [decide_eq_true h3] | rw [decide_eq_false h3]) <;> (first | rw [decide_eq_true h4] | rw [decide_eq_false h4]) <;>
    (first | rw [decide_eq_true h5] | rw [decide_eq_false h5]) <;> (first | rw [decide_eq_true h6] | rw [decide_eq_false h6]) <;>
    refine ⟨fun h => ?_, fun h => ?_⟩ <;> first | rfl | (exact absurd h (by decide)) | omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- A cyclic walk without repeats: the next entry of the list is the digit. -/
lemma nxN_walk {R k s : ℕ} (nd : (walk R k s).Nodup) (cl : (dig R)^[k] s = s) {u : ℕ} (hu : u ∈ walk R k s) :
    nxN (walk R k s) u = dig R u ∧ dig R u ∈ walk R k s := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hu
  have hk := walk_len R k s
  have g : ∀ j (hj : j < (walk R k s).length), (walk R k s)[j] = (dig R)^[j] s := by
    intro j hj
    rw [← walk_get R k s j (by omega), List.getD_eq_getElem _ _ hj]
  have ixe : ∀ (l : List ℕ) (x : ℕ), ix x l = l.idxOf x := by
    intro l x
    induction l with
    | nil => rfl
    | cons a l ih =>
      rw [ix, List.idxOf_cons, ih]
      by_cases c : a = x
      · subst c; simp
      · rw [beq_eq_false_iff_ne.2 c, show Nat.beq a x = false by rw [← Bool.not_eq_true, Nat.beq_eq]; exact c]
  have e : nxN (walk R k s) (walk R k s)[i] = dig R (walk R k s)[i] := by
    have p : (i+1) % (walk R k s).length < (walk R k s).length := Nat.mod_lt _ (by omega)
    rw [nxN, ixe, nd.idxOf_getElem, List.getD_eq_getElem _ _ p, g, g, ← Function.iterate_succ_apply' (dig R)]
    by_cases c : i + 1 < k
    · rw [Nat.mod_eq_of_lt (by omega)]
    · have e : i+1 = k := by omega
      rw [show (i+1) % (walk R k s).length = 0 by rw [hk, e, Nat.mod_self], show i.succ = k from e, cl]; rfl
  refine ⟨e, ?_⟩
  rw [← e, nxN, List.getD_eq_getElem _ _ (Nat.mod_lt _ (by omega))]
  exact List.getElem_mem _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem tableF (n b1 b2 : ℕ) [NeZero n] (G : List ℕ) (h : ∀ v < n, rowF n b1 b2 G v = true) :
    ∃ τ : Fin n → Perm (Fin n), TriRot (fun i j => Br b1 b2 i.val j.val) τ := by
  let w : ℕ → List ℕ := fun v => walk (gr G v) (dn n b1 b2 v) ((v+2)%n)
  let d : List (List ℕ) := (List.range n).map w
  have hd : ∀ v < n, d.getD v [] = w v := by
    intro v hv
    rw [List.getD_eq_getElem _ _ (by simpa [d] using hv)]; simp [d]
  have H : ∀ v < n, 2 ≤ (w v).length ∧ (dig (gr G v))^[dn n b1 b2 v] ((v+2)%n) = (v+2)%n ∧ (w v).Nodup ∧
      (∀ x ∈ w v, dig (gr G (dig (gr G v) x)) v = x) ∧ ∀ x, x ∈ w v ↔ x < n ∧ Br b1 b2 v x := fun v hv => by
    have := h v hv
    simp only [rowF, fc_eq, Bool.and_eq_true, Nat.ble_eq] at this
    obtain ⟨i1, i2, i3, i4⟩ := go_ok _ _ _ _ _ _ _ _ this.2
    refine ⟨by rw [walk_len]; exact this.1, i1, i2, fun x hx => (i3 x hx).1, fun x => ?_⟩
    rw [← nb_ok hv, i4]; simp [w]
  refine table_nat n b1 b2 d fun v hv => ?_
  obtain ⟨a1, a2, a3, a4, a5⟩ := H v hv
  have nbn : ∀ l : List ℕ, l.Nodup → nodB l = true := by
    intro l
    induction l with
    | nil => intro _; rfl
    | cons a l ih =>
      intro hl
      have := List.nodup_cons.1 hl
      simp only [nodB, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true', ← Bool.not_eq_true, Nat.beq_eq]
      exact ⟨fun b hb e => this.1 (e ▸ hb), ih this.2⟩
  simp only [rowOK, Bool.and_eq_true, List.all_eq_true, Nat.beq_eq, Nat.ble_eq, Nat.blt_eq]
  rw [hd v hv]
  refine ⟨nbn _ a3, a1, fun u hu => ⟨((a5 u).1 hu).1, (adB_iff _ _ _ _).2 ((a5 u).1 hu).2⟩, ?_, fun u hu => ?_⟩
  · refine (List.Nodup.subperm (List.nodup_range.filter _) fun x hx => ?_).length_le
    rw [List.mem_filter, List.mem_range, adB_iff] at hx
    exact (a5 x).2 hx
  · obtain ⟨e, m⟩ := nxN_walk a3 a2 hu
    have wl := (a5 _).1 m
    rw [e, hd _ wl.1]
    obtain ⟨c1, c2, c3, c4, c5⟩ := H _ wl.1
    rw [(nxN_walk c3 c2 ((c5 v).2 ⟨hv, Br_symm wl.2⟩)).1]
    exact a4 u hu

/-- Rows given as numbers, grouped by 16. -/
def pk : List ℕ → ℕ → ℕ → List ℕ → (List ℕ → Bool) → Bool
  | [], _, g, G, f => f (G ++ [g])
  | R :: l, i, g, G, f => bif Nat.beq i 15 then fc (g + (R <<< (2048*15))) fun g' => pk l 0 0 (G ++ [g']) f
      else fc (g + (R <<< (2048*i))) fun g' => pk l (i+1) g' G f
lemma pk_ex (l : List ℕ) : ∀ i g G, ∃ G', ∀ f, pk l i g G f = f G' := by
  induction l with
  | nil => exact fun i g G => ⟨G ++ [g], fun f => rfl⟩
  | cons x l ih =>
    intro i g G
    simp only [pk, fc_eq]
    cases Nat.beq i 15
    · exact ih _ _ _
    · exact ih _ _ _
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- A drawing given row by row. -/
theorem rowsN (n b1 b2 : ℕ) [NeZero n] (l : List ℕ) (h : pk l 0 0 [] (fun G => (List.range n).all (rowF n b1 b2 G)) = true) :
    ∃ τ : Fin n → Perm (Fin n), TriRot (fun i j => Br b1 b2 i.val j.val) τ := by
  obtain ⟨G, hG⟩ := pk_ex l 0 0 []
  rw [hG] at h
  exact tableF n b1 b2 G fun v hv => List.all_eq_true.1 h v (List.mem_range.2 hv)

lemma pbr {n : ℕ} (i j : Fin n) : Br n n i.val j.val ↔ (i ≠ j ∧ i.val + 1 ≠ j.val ∧ j.val + 1 ≠ i.val) := by
  have := i.isLt; have := j.isLt
  have e : i ≠ j ↔ i.val ≠ j.val := not_congr Fin.ext_iff
  rw [e]; unfold Br; omega
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- The same for the complement of the path. -/
theorem pathRows (n : ℕ) [NeZero n] (l : List ℕ) (h : pk l 0 0 [] (fun G => (List.range n).all (rowF n n n G)) = true) :
    ∃ τ : Fin n → Perm (Fin n), TriRot (fun i j => i ≠ j ∧ i.val + 1 ≠ j.val ∧ j.val + 1 ≠ i.val) τ := by
  obtain ⟨τ, hτ⟩ := rowsN n n n l h
  exact ⟨τ, hτ.cyc, fun v u => (hτ.supp v u).trans (pbr v u), fun u v g => hτ.tri u v ((pbr u v).2 g)⟩

end CycSeven
end

namespace CycSeven
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem tri_31 : ∃ τ : Fin 31 → Equiv.Perm (Fin 31), TriRot (fun i j => i ≠ j ∧ i.val + 1 ≠ j.val ∧ j.val + 1 ≠ i.val) τ :=
  CycSeven.pathRows 31 [0x1c05100b0f0215071d1a160806031b1304120a180e1711140c1e09190d0000,0x131b1e15140d1d050e0a040b0319071617181a08101c0c0911120f06000000,0x1409040d08120e1e0c1c101b170a16071a0018110f061d050b151300000019,0x9060d0713000f151e050e1618171d0b0a081c141b101a19010c0000001211,0x60716080a1b1112181d19020d0f0b01151e091a0c001017130000001c140e,0xb19161e101a0f1202090c01140d1c130a030e081b18110000001507171d,0x190c0f0a0d17131014111a041c01081b16150002180e0b0000001e1d090312,0xa16180c11030b041c0d000e14051a1912131e091501000000021d1b0f1017,0x1702150f0314050c1912181c0e00041d1e16010611000000100a1b0d1a0b13,0xe1a01051715120013181c0f1b0d0311061916100000000b02140c1e1d0704,0x161814031c13061d0f07121019080102001704000000051e1b0d1a0e11150c,0x12190e11041e00141a1703151602090d051c000000070118081d100f06131b,0x7150312010e021c091911180f1e141a100000000004171b1d130a05160806,0x4140b1d1809010a080617070016131e0000000f051103151a10121c1b1902,0x8111a17021d100106041b0507150c000000191c031e1213090b001418160a,0xd0805060c071419011e1d0015090000000b120316131b021c1711180a041a,0x1503120007161e1a021b0c0d1d00000018050e04130b060117190809140a1c,0xc13171916011c030d0e051e000000041d09141b020f0a1a150718000b0608,0x1a1006091d0a03020b0f070000001c0c08041b1e1418150e0016170119050d,0x11170802151c0c1b030b0000001d0a09071005011916000d180e061a041e0f,0x1b0f090e0604080d000000000a0c0218031d10171c0519121611010b1e1a07,0xf040210000c090b0000001a08061e1211071d1301191c0a0d030e17051b18,0x30007180b08040000000609051a190a011102121e0c0d1d0e1b1c13100f14,0x20a0c13100f000000030b1d041c06051b1408150d1a1e0019010711120e09,0x1001111e050000001b000f0609040e03021a13071d15141c0a0816120c0d0b,0xb0e1304000000061009080a021b05170c01151d120d160f1e1c1407001103,0x5120a0000000d09111301031e0717001c060f16041d021014180b080e0c15,0x180d00000011160e05011e170c0b150814020700061204030f09190a131d10,0x10000000e05071104080a19101800060b03170d1a141316120f020c15091e,0x1090b0a13070c0d111a0e1214191b060517020f0403001510081816,0x1412061b080a1002010b131815090f111907030e0c041a0d16171c05] (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem tri_55 : ∃ τ : Fin 55 → Equiv.Perm (Fin 55), TriRot (fun i j => i ≠ j ∧ i.val + 1 ≠ j.val ∧ j.val + 1 ≠ i.val) τ :=
  CycSeven.pathRows 55 [0x182b3123061234022726291b331f0d053609202d2f1e3025070424160a0c0f151c1a2a282c0821351022030e13172e141d0b1911320000,0x191a251407130c26342232051b062b2033230911100d2f180a310f280e1c271e242a3536080312161d150421292d0b2e302c1f17000000,0x1505070a0034090614251c160c2304130d1e1a280f302a2c29352d12312211101f0e2017322b0b08271918242e1b211d3633260000002f,0x1f2c1e2a0f0b28140a190724252d1a1b2034171012182933302f271326350501312b0d083600162221061d2e321c230e0915000000110c,0x16321f17122b291c0b341b1510332d35021a0f2e092a25012718312213003607080a24210d0e2f2c26231e140630201911000000280c1d,0x1c142e0216260b230e1d01171e1a32292d0c0a361b08340f112a202f213124302503221f07093312192c1300100d281500000018352b27,0x2231527300901351628141e212c261a2e362b1b0c17310b0f0034191812130e111f1c242a04201d222d33082503100000000a0d2f2932,0x2f09292b360a1d2801102e1120150f242113160d2619332231021f1825042a0b3005001c0c350e27031a231b2d1400000012172c34321e,0x23311d102b27250d001a17302e2f05180a2c32031c02040c152d29341e1f28221b26190e2036062a33352401140000000b2116130f1211,0x331b1c1a193604272b011e0c170f1332180e34162e26282d0b1203021d1423002a2f07102129151f20052c0d0000003531112206302425,0x1712132c0328160e020721292d01141c3506192f342b1b2a252011362330320f0c270800221d050d18101f00000026310424152e331e1a,0x120f19182a25362c03133527232b16210e32021533012d1a2f260d07222420281d340411291c1b1400090000001e06171f302e31100805,0x2e202f060e1d1c0f3111091835172423102808071a2c360a04031415322602212d3329051b1e271334000000162b1f12222501002a3019,0x11081b31151a18321006053516191f2e2c1d2204002d1e3613172a20070229342701253324300a2b0000001c0f0b2f2303091214262128,0x241d0c08142a22162930271f191e2302041b1218060309341c01212b20050a362c31282d35330000000032262f251310172e1107151a0b,0x2b002726201611191a1b040d083431072a141333032515092306301d2c21122e01360b0c052d0000000a2f35172902281e1f2432221c18,0x27292c05182115043235191c361b340c2b31281d1400062f1a301e0b2416251203091f2001000000072e26020d13332d080a2a2317220e,0x8071a0e2c190d34200f220214092125291f1527171b26310c0a0b2a33322e2435281d2f0000003004362d131c05002b161e0601182303,0x30e2825021c1f1e3321002e060b152d302a0d2c0a09082716141a0c2923342f26202b000000171824040736351d0105190f32221b1031,0x117210d2e292a11300e23362216002b192f061c200410052c32071f35152602331d0000000b0924081e0f2d34280325180c1a1b27310a,0x20012336342d242b17291612000c0e311b0d0426051f0210181106273008211a1e0000001d2a222532031c0f28190a092c350b2f2e3307,0xf270b0c1a0e2d09351f2f030125110a08221c21181d12062e13332c002a3126000000192824302002321b2304101e2934072b05360d17,0x341126132203071a1d0c0e210920180d120501252d273502140b00081f331c0000002c291e0619312f2a0a28302304242e3236102b0f1b,0xe1e0d30271b05120f32312d1f260b3415201119080c1a1c01232825142f000000002e351022020a061d2907362a2c04212b3324130309,0x41c122d0a152c31112f2520070d08011310050935140b243429162e2a00000028221e060f02320023302b330e26271b1a031d210c1f36,0x1e03201611050a17251c1f331530221d0c270b12020f2e08282b0135000000231013092606312c2f2a290034243214211b0e072d0d3604,0x1d132b110c0214212a360f2318122c300307100a0b050e1608092600000006202f3217041c341e2e0131221f00332d0d27292528243515,0xa19081f1d2e1e051833150e1124011428172f3004360d13320f000000060731000c26030221292d253412102035160b23222c27092a2b,0x2a21061529040f33280226320d0817031a2e0020250e050710000000122d351f18240c23310a2b011e0b30112734221314362f092c1916,0x28022422130110032c0820190518331f0b2b29172a2f0a26000000323627040d2e2112150914231b35253116111a34300f2d000c070e06,0x322d18281b07030b1531132226021904240a2e0f2733230000000e30103614351208160d2f051c0629201109012c1a002b2a0c34251721,0xd240e03231132102609022f0a2235121d001831072e0000002717330b2c012a1a2d211b302514052b2808060c0f191c15133436160429,0xc1605072f060001190b30310203093311042d1e280000000d2c230a17342b25290f3622152e13321a1b35181d0e122a101c0826142724,0x1b33361e2524021d1f0d0c0a04322e16090f302900000014001535112f0703062b2318342d2831191c0117272c1205262a1a130e080b10,0x31180a0b352f2600091636341d2e201e071c2700000013292b3308050c2815113225102a032c01023024061a1204171f0e141b0f192d0d,0x52e300f2d1f1b0a04001226312102111416000000151c32201013062b170e1d090b342c1901031e2807272a1a18360c352f0d08292533,0x2d2a092e082c211b1e2033062f1d1022320000000d31003526341529020a1f030711300f0e171a043612281905010c271318142b0b161c,0x628032f0b1035131c2b081d12360c190000000115321711020d220e042e2c1b23290f0733271821091405311e00301a0a16202a2d341f,0xa32012435123606050d100f111b0000001e2b3007032e2a1f2c141c1309293417231816200c330b02191d0821152228310e1a042f2d,0x2904172009141a2d0d122a13300500000011070c240b011d22190a030625083221351b021f2336342c16102b152f310f33001e1c0e182e,0x2c1f101d050f2b2a21041a013200000006350c0e1911220d33362e26031e161c0b120a0934152407140025173120182f2d080230231b13,0x252f0f04213319082203060b0000003617151b021f2316000e243210050d1d0c13072d311a2635092e1814122b111c34012730201e0a2c,0x100c2d0028232724080a340000002f2c1e03350b13060717052236012e0e1a090d191130251b0426311c02321f160f18121d2133201514,0x130d22191c20081f12170000000a300b232d031a1e16180e06251000341d0c0502042f27140726361b0f0929212e323324013115112835,0x220b2a2401172015070000002700360e1c183113110a1d19092e020428103008141b061e2332341a1626212f330c2503290d0f351f0512,0x1a10041b171e0e18000000253414062f00023632011224153505190f0803332b2230310b270c0711132116202a1f1d0a0d2628291c0923,0x30150112100c130000001d091a0e1c001f19333529281121241625310f201b14061e02322b180d170527360403222a2c2634230b0a0708,0x2606111c0d18000000270b142835070901332a05311a322b12210424160f2d190e2c032517131f0c0a08341e23152936021b101d002022,0xb2500351f000000361518281304032a220814340e242c121b070c2327290d330a101a2e260f1d1c2d11010519022b163217091e210620,0x9260229000000221b1424040e130a08050b212a36102b232d0c12170d112f2c0f182701001f252815332e030706351e20191c161a1d34,0x722140000000620132311080b1c2a173421261f16290f30361b2b1e1509102d050d0e1d04192e030c2f1a25182724010028350a122c02,0x14300000000d172524180a0703311e060f122c001d35271b21282f2d092b0b04191c01162e1a08231113152202360e200c10291f05262a,0x210000002600230c052a101a2c07120f16011d142b1319040308090d110b1e273606320a182f28291f170e1522241b021c202d25312e30,0x2104083329231e03002410251531301f06321c0c28170e1809011b2213202e051a0a162d0b122b2a2c26070d112f0227191d140f,0x16091e222e070c24280f1c271d102f290e082c341403191a05212d01000a0402332b0b0d2a15171f20301b31113225231812061326] (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem tri_79 : ∃ τ : Fin 79 → Equiv.Perm (Fin 79), TriRot (fun i j => i ≠ j ∧ i.val + 1 ≠ j.val ∧ j.val + 1 ≠ i.val) τ :=
  CycSeven.pathRows 79 [0x134729234639324b253e143a3512420e330a4506314a434805443740113c21380f101f0c0d081d4c0b4d1b4e092e192a07261722361e151a042749342f30412c2d283f242b203d0218033b161c0000,0x3a381216242d0407063908350a490c150e37100f4b434a34032b324118231a051c191e092014223d4e0d1133264528212a172c2f2e13301b4d313648273b4c0b3c1f3e25401d42294447463f000000,0x394b2b2527441540163c37384910350c4708334a453631461442133e233a1112210e0f0a1f4c0d4d1d4e0b301b2c092819240020171c0629483b3432432e2f2a41262d223f041a053d181e00000007,0x3c3a38182609083b0a370c150e17100112114b454a14292d34431a251c071e1b200b2216243f4e0f133528472a232c192e313039321d4d33002f063d4c0d3e214027421f442b464948410000003605,0x3b152d272942183e013a4612370e490a354a4700333445443940253c13382310110c214c0f4d1f4e0d321d2e0b2a1b260222191e082b143d364b1730312c43282f2441061c073f1a20000000094816,0x3e3c3a1a283d0c010e171019120338134b474a162b3f4c451c271e09201d220d241826414e1139372a492c252e1b3033323b341f4d350231080b0a0f402342294421462d4815144300000000072f36,0x3d172f292b40033c48380110150c374a4902353647323342273e393a2512130e234c114d214e0f341f300d2c1d2804241b200a2d163f004b19441a2e452a312643081e09411c220000000b1418463b,0x403e3c1c2a031019121b38053a394b494a182d414c114229200b221f240f261a28434e133b012c152e27301d3235343d36214d3704330a0d0c3f0e25442b4623482f1417164500000002093100471e,0x3f19312b2d3e143a0312170e014a150437004934353047403b3c27383910254c134d234e113621320f2e1f2a06261d220c2f1841024b1b461c42052c3328450a200b431e240000000d161a483d4429,0x42403e1e2c1b381d3a073c3b4b154a1a2f434c134427460d24212611281c2a454e393d032e173029321f3437363f00234d0106350c0f0e411005122d4825143116191847000000040b330249202b22,0x411b332d2f3c05381910034a1706010215363732492e353e293a3b12274c394d254e130023341130212c08281f240e311a43044b1d481e440740162a470c220d4520260000000f181c143f462b423d,0x444240202e1f3c093e3d4b174a1c31454c394629482f142328132a1e2c474e3b3f053019322b34213601004102254d0308370e1110431207381d3a271633181b1a49000000060d350415222d240f26,0x431d352f313a1b12054a19080304170001341530372c493c3d38294c3b4d274e390225361332232e0a2a212610331c45064b1f1420460942183e070e240f472228000000111a1e1641482d443f402b,0x46444222300b403f4b194a1e33474c3b482b1431162918392c202e494e3d4107321b342d36230003024304274d050a011013124538093a1f3c213e351a1d1c15000000080f370617242f261128252a,0x451f37313338074a1b0a0506440203361732012e1510263a2b4c3d4d294e3b042700393425300c2c232812351e47084b211622480b111a40093c1d1949242a000000131c201843142f4641422d3e3f,0x4846442432414b1b4a2035494c3d142d1633182b1a371c2230154e3f4309341d362f00250205044506294d070c03123938473a0b3c213e23400d421f1e170000000a11010819263128132a272c3b2e,0x4721013335261d0c07081b0405001934033017122813154c3f4d2b4e3d0629023b3627320e2e252a4a3720490a4b231824140d461c420b3e1f3a09382c000000391e221a4516314843442f40413c2d,0x144846264e1d342237154c3f162f18351a2d1c011e2120171341450b361f0031022704070647082b4d090e05383b3a493c0d3e234025420f44434b4a0000000c19030a1b28332a392c292e3d302432,0x49230335370e090a1d0607021b36053219382a3917282e4d2d4e3f082b043d0029341030272c3a0122150c4b251a26160f481e440d40213c0b4a1f0000003b20241c4718331445463142433e2f4c41,0x164a4828112401174c4118311a371c2f1e032023221b1043470d002102330429060908490a2d4d0b38073a3d3c153e0f40254227440e46454b1f0000003639050c1d2a352c3b2e2b303f322634194e,0x27373b114d0019344930252c0f2823240d20211c0b4c1f4b012e022a47263222451e351a434a33464142313e3f3a2f123d0e2d1606172b040a000000094e1d40073c1b380510480c03081839362944,0x2a2826041246173d4431061108190a070c1d0e02102d4e1b1a291c471e012003224924234b334a00392b4c1f2c0d2e13300b323b3437362f00000021254538353a0f3c053e41402742094d43483f18,0x29013d1339360232272e112a25260f22231e0d4c214d0b30042c492834244720371c454a354843443340413c31383f102f1808192d060c0000001b4e1f42093e1d3a0712140e050a1a3b002b464b03,0x2c2a2806383f463308130a1b0c090e1f1004122f4e23272b1e4920032205241526254b354a023b2d4c212e0f3039320d343d360100310000004819473a373c113e0740434229440b4d4514411a1d1c,0x2b033f393b342930132c2728112425200f4c234d0d4e212e152a36264922011e474a371445463542433e333a4112311a0a1b2f080e0000001d0004440b401f3c09381610070c1c3d022d484b053206,0x2e2c2a083a350a390c1d420b1021120638314e2529493c1522052407261728274b374a043d2f4c233011323b340f363f00030233000000141b4148013e0e40091345442b460d4d4716431c1f1e2d20,0x2d05413b3d32392e292a13262722114c254d0f4e23460d2c002815240320494a0116474837444540353c4338331c0c1d310a100000001f0206362b42213e0b3a1812090e1e3f042f144b0734083017,0x302e2c0a3c3b0e1f100d122338083a334e272b153e034007260928192a294b014a063f314c253213343d3611004102050435000000161d4314370c39420b4447462d480f4d4918451e21202f221724,0x2f07433d3f302b2c39282924134c274d114e25480f44232a17260522154a0318491401464742373e453a351e0e1f330c12000000210408002d343b400d3c1a380b1020410631164b09360a32192e02,0x32302e0c3e21120f38253a0a3c354e292d174005423b440b2a1b2c2b4b034a0841334c273439363f0013024304070637000000181f4516010e3d100d4649482f14114d151a47202322312419260928,0x3109453f412e3b2a2b26394c294d134e2714114625420f280724174a051a1516034849440140473c37201021350e3800000023060a022f363d322d3e1c3a0d1222430833184b0b000c341b30042c19,0x3432300e40113a273c0c3e374e2b2f194207443d460f481d2e2d4b054a0a43354c29363b004102390445060908010000001a21471803103f12233815143116134d171c4922252433261b280b2a0d2c,0x330b4741432c2d283b4c2b4d394e29161348274411401e26194a071c1718051415460342493e0122122337103a00000025080c0431003f342f303d3c0f3824450a351a4b0d020e361d32062e1b2a09,0x3634321042293e0e40014e2d311b4409463f48111417162f4b074a0c45374c2b003d0243043b0647080b0a030000001c23491a05124138253a133c3318394d191e1524272635281d2a0d2c0f2e1f30,0x350d4943452a3d4c2d4d3b4e2b18391429461342203e114a091e191a07161748054415400324382501123c000000270a0e063302413631323f2e2f3a26470c371c4b0f0410001f3408301d2c0b281b,0x363412441042034e2f331d460b48411413161918351a094a0e47014c2d023f0445063d08490a0d0c050000001e25151c0738433a273c393e2b403b4d1b2017262928372a1f2c0f2e11302132314b,0x370f1545474c2f4d3d4e2d1a3b162b4839442240133c28201b1c091819140746174205263a2703383e000000290c10083504430033344130312c3f490e011e4b1106120221360a321f2e0d2a1d4a0b,0x2004a3836054e31351f480d14431639181b1a371c3d4d1049034c2f04410647083f0a150c0f0e070000002027171e093a453c293e3b402d4212441d2219282b2a012c212e113013322334334b0b46,0x1111747104d3f4e2f1c3d182d143b462442393e2a15131e0b1a1b160948194407283c29053a400000002b0e120a3706450235364332332e414c3103204b4908380423000c3421300f2c1f4a0d221d,0x402003a48333721140f1645183b1a1d1c011e3f4d1f24054c31064308490a410c170e111009000000222919200b3c473e2b403d422f443846074e1b2a2d2c032e2330133239342536354b0d4a1215,0x3131949154e311e3f1a2f163d4826443b402c171205221c1d180b141b46092a3e2b073c420000002d10380c01084704370045343530434c334d414b390a3a0625020e362332112e214a0f241f200d,0x604023c1423161118471a3d1c1f1e0320414d21261d2c3308450a150c430e191013120b000000242b1b220d3e49402d423f4431463a48094e35012f2e0530253239343b362700374b0f4a3817074c,0x5391b151720411c31183f1428463d422e193807244b3b1a0d161d480b2c402d093e440000002f123a0e030a4906010247363732454c354d434e330c3c082704100025341330234a112621220f1e1f,0x806043e16131a491c3f1e21200522434d23281f2e3130470c170e45101b1239380d000000262d1d240f4015422f44414633483c140b4e37032518073227343b363d002902014b114a3a19094c350a,0x73b1d17191e331a41162a483f44301b3a09264b3d0e3e181f140d2e422f0b404600000031383c10050c1508030449000134474c374d454e3522430a2906120227363932254a132823241120211c0f,0xa08064018151e412023220724454d252a213033320934191047121d383b3a0f000000282f1f26114217443146434835143e160d4e0105271a391c29363d003f022b04034b134a3c1b0b4c370c490e,0x93d1f191b1c43182c144146321d3c0b284b3f10400c2b160f3044310d4248000000333a3e12070e170a050615020336494c014d474e372445203508380429003b34274a392a25261322231e111a21,0xc0a08421a432225240926474d272c233235340b362b0049381f3a3d3c110000002a3121281344194633484514371640180f4e0307291c3b1e17203f0241042d06054b394a3e1d0d4c010e15101b12,0xb3f211b1d1a2e164348341f3e0d2a4b4112420e2d0a3a3246330f4414000000353c40380910190c070817040500154c034d494e01264722371e45062b023d36294a3b2c272839242520131c231811,0xe0c0a441c27260b28494d292e253437360d002d024104213c3f3e130000002c33232a39461b48351447160118421a114e05092b1e3d201922452443062f08074b3b4a401f0f4c031017121d38153a,0xd41231d1f1845143621400f2c4b433844102f0c3c082d35114616000000373e423a0b121b0e090a19060702174c054d154e032849240120471c30043f002b4a3d2e292a3b262722391e251a133448,0x100e0c461e0d2a154d2b30273601000f022f04430645084140390000002e35252c3b481d1437164918031a441c134e070b2d203f221b2447262928310a094b3d4a4221114c051219381f3a173c233e,0xf43251f21164a2342112e4b453a4612310e3e0a2f064100180000000140443c0d381d100b0c1b080904194c074d174e052a15260322491e321a47022d483f302b2c3d2829243b20271c3936143713,0x12100e4820174d2d3229000302110431064508470a330c3b0000003037272e3d141f160118151a051c461e394e090d2f2241241d2649282b2a0f2c0b4b3f4a4423134c07381b3a213c193e25404342,0x4c45272123254413304b473c48383310400c310843042f0000000342463e0f3a1f120d0e1d0a0b061b4a094d194e072c172805241520341c4918021141322d2e3f2a2b263d22291e3b00160139141a,0x4b121014222f002b02050413063308470a490c350e0d000000320129303f162118031a171c071e48203b4e0b0f312443261f28152a2d2c112e194d414a4625394c093a1d3c233e1b40274245443d34,0x1525054e010c1f0809041d0007341b3a2c3b192a30000000410a2d063f022b361232292e3c0324170e4b271c2818111420460f42233e0d4a21100b263d22131e491a3516474833444540314c434d2f,0x1816142a00194c431a331c011e3120052225241d0000000f02230435062b080b0a150c2f4d0d12093c3f3e17401142274429461348474b214a2603103b070e1f2c372e3d302d32413428361b4e4549,0x17270701030a0b061f0209361d3c2e3d1b2c320000003f0c2f0841042d0038342b303e052619104b291e2a1a13162248114425400f4a23120d0e21242820151c3718491435464742334c454d314e43,0x1a18162c02451c351e03203322072427261f000000123d250637082d0a0d0c170e314d0f380b3e41401942134429462b483914494b234a28051b4c0910212e01303f322f3443362a001d4e47151104,0x19290903050821040b001f3e303f1d2e3400000041262a0a43062f023a362d324007281b124b2b202c1c3918241413462742114a25380f10230c0d22171e011a151637484944354c474d334e450e31,0x1c1a182e043720052235240926292821000000383f0b12010a2f0c0f0e1910334d113a0d4043421b4439462b482d143b16154b254a2a071d4c471e233003324134313645002c021f4e491713062708,0x1b2b0b0507060d02214032411f303600000043282c24190831043c002f3442092a1d384b2d222e1e3b1a261639482944134a273a1112250e0f0a2320031c171801141546374c494d354e4710330c45,0x1e1c1a3006072437260b282b2a230000003a410d382532310e11101b12354d133c0f4245441d463b482d142f163d18174b274a2c091f4c4920012205344336330047022e04214e15193908290a030c,0x1d2d0d07090423423443213200000000452a2e261b2205063e023136440b2c1f3a4b2f2430203d1c28183b142b46394a293c13382710110c25080f1e191a03161748014c154d374e4912350e470a33,0x201e1c320801280d2a2d2c250000003c430f3a2734073613121d38374d393e114447461f483d142f1631183f1a194b294a2e0b214c1522032409264500350249043006234e171b3b0a2b0c050e3310,0x1f2f0f090b02364523340e000000472c30281d2407201b043300460d2e213c4b312632223f1e2a1a3d162d483b4a2b3e393a29121344270a1106251c05181914034c174d014e15383710490c350840,0x22201e340a0f2c2f2e270000003e45113c2936090047021f3a014d3b401346494821143f163118331a411c1b4b2b4a300d234c172405260b28032a370415063208254e191d3d0c2d0e071035123938,0x2131110b0d47253604000000192e322a1f2609221d1e0702480f30233e4b3328342441202c1c3f182f143d4a2d403b3c2b383910290c13082746001a1b16054c424d034e173a0112150e370a490635,0x242220360c3130290000004047133e2b000b0249040106034d3d423948151423164118331a351c431e1d4b2d4a320f254c192607280d2a052c112e1708340a274e1b1f3f0e2f10091237383b3a213c,0x2333130d0f14060000001530342c21280b241f20091c1d113225404b352a362643222e1e411a31163f002f423d3e2d3a3b122b0e390a294802492718074c1b4d054e193c03381710010c440837044a,0x262422000e2b000000424939402d020d0415060308190a3f443b1417162518431a351c371e45201f4b2f4a3411274c1b28092a0f2c072e13303332360c294e1d21411031120b38013a3d3c233e054d,0x2535390f340000001732362e232a0d2621220b1e1f1a0927424b112c002845243020431c3318414a31443f402f3c3d382d103b0c2b1404152902084c1d4d074e1b3e053a1912030e460a0106161337,0x2826244d00000044153b022f040f061708050a1b0c000e3d161918271a451c371e01204722214b31103613294c1d2a0b2c112e0930393235342d462b4e1f23431233380d3a033c3f3e254007424114,0x11144e000000272400222320211e1f1c1d1a1b18191617122510480e0f0c0d0a0b08090607040502034c0136373435323330312e2f2c2d2a2b28294d15132646474445424340413e3f3c3d3a3b3839,0x3849000000283526332431222f202d1e2b1c291a2718254e45124310410e3f0c3d0a3b083906130411020f000d360b3409320730052e032c012a3716231421481f461d441b421940173e153c4d3a47,0x4a00000025221320111e0f1c0d1a0b18091607140548030e4e0c230a21081f061d041b0219001736153449324730452e432c412a3f283d263b243946014437423540333e313c2f3a2d382b12291027,0x2134b11000f360d340b320930072e052c032a0114234821461f441d421b40193e173c153a493847124510430e410c3f0a3d083b0639044a2837263524332231202f1e2d1c2b1a2918271625,0x36374c120f100d0e0b0c090a07080506030401024b2421221f201d1e1b1c191a17181516491447484546434441423f403d3e3b3c393a13381100354a333431322f302d2e2b2c292a2728252623] (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem tri_103 : ∃ τ : Fin 103 → Equiv.Perm (Fin 103), TriRot (fun i j => i ≠ j ∧ i.val + 1 ≠ j.val ∧ j.val + 1 ≠ i.val) τ :=
  CycSeven.pathRows 103 [0x1963352f5e4b445a31561a52474e5f4a45165d12430e5b0a410659623f60055c495817542d50154c2b1813142910110c27080f6425650d6623400b3c213809341f30072c1d2848241b200433614657423d3e553a3b365332392e512a37264f021e034d1c220000,0x4c4a181c303b040b0607084b0a470c5f0e61101b12491413161563596246033944571e2f2055222d24052621280d2a092c1a2e51661117453241345b362b381d3a1f3c3d3e1940234243653f4860334d644f4e0f502952315427563758255a355c5d5e53000000,0x4b61373133631b581c5449505c4c47185f1445105d0c43085b624148595e1a5a19562f52174e2d4a15162b12130e290a116427650f6625420d3e233a0b362132092e1f2a00261d220635604d46443f40573c3d3855343b30532c3928510420054f1e2400000007,0x4e4c4a1e320d08090a4d0c490e61101b121d140116151817635b621a353b465920312257242f260728232a0f2c0b2e1c3053661319473443365d382d3a1f3c213e3f404b422544456541003d064f64515011522b5433562958395a275c375e5f60550000004805,0x4d1b3933355a1e5601525e4e494a611647125f0e450a5d6243005b46415c4b58315419502f4c17182d1415102b0c13642965116627440f40253c0d3823340b30212c02281f2408371a4f48631d42593e3f3a57363d32552e3b2a5306220751202600000009601c,0x504e4c20340b0c4f0e01101b121d141f160318174a19635d621c3751645b22332459263128092a252c112e0d301e325566154b493645385f3a2f3c213e234041424d442746476543023f080f0a535213542d5635582b5a3b5c295e3960611a5700000000073d48,0x4f1d3b35375803546050014c1b1849146110470c5f6245025d4843445b5a33564b52314e194a2f1617122d0e15642b65136629461142273e0f3a25360d32232e042a21260a391c5100631f5c2040413c59383f3457303d2c550824095322280000000b1a1e5e4d,0x52504e2236511003121d141f162118054a194c4b635f621e395364555435265b28332a0b2c272e13300f3220345766174d0138473a613c313e2340254243444f46294849654504410a110c0d0e15562f58375a2d5c3d5e2b603b1a1b1c5900000002093f005d24,0x511f3d3739561a52034e1d4a01161b12490e616247045f0045465d4243584d5433504b4c311819142f1017642d6515662b4813442940113c27380f342530062c23280c3b1e530263215e225a053e5b3a413659323f2e570a260b55242a0000000d1c20604f5c35,0x545250243805141f162118234a074c4b4e4d636162203b5564575617585d2a352c0d2e29301532113422365966194f033a493c1b3e334025422744454651482b0001654706430c130e0f105312315a395c2f5e3f602d1a3d1c1d1e5b000000040b41025f263728,0x53213f393b5405501f4c03181d1401101b624906610247485f4445405d5635524d4e334a4b16311219642f6517662d0015462b42133e293a11362732082e252a0e3d205504632360245c07581c3c43385b344130590c280d57262c0000000f1e221a515e375a4f,0x565452263a2118234a254c094e4d504f631b62223d57645958195a335c372e0f302b321734133624385b664b51053c013e1d40354227442946474853002d0203654908450e15101112551407163b5e3160411a2f1c3f1e1f205d000000060d43046128392a5f2c,0x5523413b3d52214e054a1f1603121d6201081b044900614647425f3e45544f50354c4d1833144b64316519662f0217482d4415402b3c133829340a30272c103f22570663251a265e095a1e56073a5d3643325b0e2a0f59282e0000001120241c5360395c515837,0x585654283c254c274e0b504f5251631d62243f59645b5a4b5c355e3d6011322d3419361538263a5d664d53073e03401f42374429462b48490055022f040565010a47101712131457160918234a331a431c311e412021225f000000080f45061b2a3b2c612e3930,0x5725433d3f50074c211805141f62030a1d0601021b4849446140473c5f52374e4f4a35164d6433654b66310419002f4617422d3e153a2b360c32292e124124590863271c28600b5c20580954233845345d102c115b2a300000001322261e551a3b5e535a395651,0x5a58562a3e29500d52515453631f6226415b645d5c4d5e37603f1a351c2f364b38173a283c5f664f5509400542214439462b482d000102570431060765030c49121914151659180b4a254c274e451e332043222324610000000a1147081d2c3d2e1b303b321334,0x5927453f414e234a07162162050c1f0803041d0001461b42493e613a4750514c37184f6435654d6633064b02314819442f40173c2d380e342b301443265b0a63291e2a1a0d5e225a0b56255209365f122e135d2c3200000015242820571c3d60555c3b58535439,0x5c5a582c400f5453565563216228435d645f5e4f60391a411c371e47204d3a193c2a3e616651570b42074423463b482d002f020304590633080965050e01144b1617185b4a0d4c274e29502b523522452425261b0000000c13490a1f2e3f301d323d3415363138,0x5b294741434c09182362070e210a05061f0203481d4401401b3c4938614e394a516437654f6635084d0433004b463142193e2f3a10362d321645285d0c632b202c1c0f60245c0d5827540b50251430155f2e3400000017262a22591e3f1a575e3d5a55563b5253,0x5e5c5a2e425558576323622a455f646160511a3b1c431e3920492237244b3e2c401b6653590d44094625483d002f02310405065b08350a0b65071003164d18194a5d4c0f4e29502b522d541156472627281d0000000e15010c213041321f343f361738333a4f3c,0x5d2b4943454a25620910230c07085a0405001f4603421d3e013a1b16324c536439655166370a4f0635024d4833444b40313c12382f3418472a5f0e632d222e1e111a265e0f1729560d52274e0b2161303600000019282c245b20411c59603f5c57583d5455503b,0x605e5c3044596325622c4761641b1a531c3d1e45203b220124392649282e421d66555b0f460b4827003f023104330607085d0a370c0d65091205184f4a4b4c5f4e11502b522d542f561358575a292a1f0000001017030e2332433421364138193a353c513e4d40,0x5f2d014547320b12250e090a23060702214805441f40033c1d1834191b643b655366390c510837044f0035464d42333e143a313662492c6110632f243020131c2860115c2b580f5429500d4c274a380000004b2a2e265d22431e5b1a415e595a3f5657523d4e55,0x1a605e326627462e491b641d1c551e3f2047223d2403263b28012a2b2c1f19575d11480d002902410433063508090a5f0c390e0f650b14074a514c4d4e615013522d542f563158155a595c5b636200000012210510253445362338433a4b3c373e53404f423044,0x612f0347491427100b0c25080904230007462142053e1f4a364b1d343a6555663b0e530a3906510237484f443540163c33384c012e1b126331263222151e2a1a135e2d5a11562b520f4e29620d0000004d2c30285f2445205d1c43605b5c415859543f5057643d,0x1c6260341730011d641f1e5720412249243f2605283d2a032c2d2e2316595f13000f022b0443063508370a0b0c610e3b1011650d4a094c534e4f501b5215542f563158335a145c5b5e5d6329000000484b071227364738253a453c4d3e39405542514432462166,0x33494d1765001f466142313e153a2f3613322d2e112a2b260f2229640d630140023c5f3844345d30472c5b28452459204362575e415a55563f52534e3d4a51163b124f0e391c061d37040a00000027660b5825540950234c071821140510600c03081e4b48355c,0x36343204185e1d515c410617083f0a150c1f0e09102712231402163b662520212235245f264928012a032c612e2d302f634362004b37643938293a113c193e0f404f420d444d4647483d0000002b315d4a594c454e135005520754555633580b5a5b655760531e,0x35014f194b4802443340173c313815342f30132c2d2811242b640f652942043e613a46365f32492e5d2a47265b2245625960435c5758415455503f4c53183d1451103b1e081f39060c00000021660d5a27560b52254e094a231607121a0e050a204d00375e6303,0x383634064a535e4308190a410c170e21100b122914251604183d662d33232437266128012a032c052e1b302f3231634562024d39643b3a2b3c133e4b40114251440f464f4849003f000000601f5f4c5b4e47501552075409565758355a0d5c5d65591a55202722,0x3703514b4d463542193e333a17363132152e2f2a13262d6411652b660f401b3c4838613401305f2c49285d2447625b1a455e595a43565752414e554a3f1653123d200a213b080e0000002300045c29580d5427500b4c251809141c10070c224f02396063054406,0x3a3836084c450a4b0c430e191023120d142b162718064a3f662f35614e39281b2a032c052e07301d32313433634762044f3b643d3c2d3e15404d4213445346114851000102410000001a2155605d504952175409560b58595a375c0f5e5f655b1c572229242526,0x3905534d4f444b40353c193833341730312c15282f6413652d66115e2b3e003a1b360332612e012a5f2649625d1c47605b5c455859544350574c411855143f220c233d0a1000000025020648375a0f5629520d4e274a0b161e12090e2451043b1a63074608421d,0x3c3a380a4e4d0e45104b1225580f162d18294a084c416631371b505f521d2c052e073009321f3433363563496206513d643f3e2f4017424f4415465548130053020304430000001c23571a470c015414560b190d5a5b5c395e116061655d1e59242b2627283b2a,0x3b07554f5142373e4b3a35361932332e172a316415652f6613602d5c113c1d3805341b30032c612801625f1e491a5d5e475a5b564552594e434a571641240e253f0c120000002704080039464d582b540f50294c0d1820140b102653063d1c6309480a441f4002,0x3e3c3a0c5047124d14271611182f4a2b4c0a4e436633391d5261540356073009320b34213635383763016208533f64414031421944514617485700150255040506450000001e25591c490e4f104b580d5a0f5c5d5e3b60131a1b655f205b262d28292a3d2c1f2e,0x3d09575153404d3c37384b343530192c336417653166151a2f5e135a2d3a07361d32052e1b2a03626120011c5f60495c5d5847545b50454c591843261027410e1400000029060a023b484f44395611522b4e0f4a22160d122855083f1e630b000c462142043e1f,0x403e3c0e524f162918134a314c2d4e0c504566353b1f541b5605584d5a0b340d362338373a396303620a554164434233444b465348190059021704570607084700000020275b1e0110511249140f5c115e5f603d1a151c1d6561225d282f2a2b2c3f2e21300932,0x3f0b5953553e393a4d3637324b2e356419653366171c3160155c2f5813381f3407301d2c05621b22031e611a015e5f5a49565d52474e5b4a452812294310160000002b080c043d0051463b424f542d50114c24180f142a570a4120630d020e4823440640213c09,0x42403e10542b4a154c334e2f500e524766373d21561d58075a4f5c115e0f38253a393c3b6305620c574364454435464d4855004b025b0419065908090a4900000022295d2003125314011651181360611a3f1c171e1f651b245f2a312c2d2e413023320b340d36,0x410d5b55573c4f3839344d3037644b653566191e331a175e315a15562f3609321f2e07621d2405201b1c0360615c01585f5449505d4c472a142b4512180000002d0a0e063f0253483d4451403b52134e264a11162c590c4322630f04100025460842233e0b3a21,0x4442401256174e3550315210544966393f23581f5a095c515e1360151a273c3b3e3d6307620e594564474637484f0057024d045d064b085b0a0b0c01000000242b5f22051455160318534a2d4c1b1c411e192021651d26612c332e2f30433225340d360f38113a,0x430f5d57593a3b364f3239644d6537664b20351c1960335c175831541534213009621f2607221d1e051a1b5e035a615601525f4e492c162d47144a0000002f0c1008410455003f4653423d3e5150284c13182e5b0e4524631106120227480a4425400d3c23380b,0x464442145837523354125601663b41255a215c0b5e5360151a171c1d1e3d403f630962105b476449483900510259044f065f084d0a5d0c0d0e03000000262d612407165718054a554c2f4e195043204b2223651f281b2e35303132453427360f38113a133c293e,0x45115f595b3851343b644f6539664d22371e4b1a355e195a335617522a320b62212809241f20071c1d60055c1b5803546150012e182f49164c000000310e120a43065702414855443f40533c3d4e154a305d104726631308140429000c4627420f3e253a0d3623,0x484644165a3556145803663d43275c235e0d60551a171c191e1f20452241630b62125d496401003b0253045b065108610a4f0c5f0e0f1005000000282f1b260918594a074c574e31504b5239544d242565212a1d303732333447362938113a133c153e2b403f42,0x4713615b5d363d6451653b664f2439204d1c37604b5c355819542c501762232a0b262122091e1f1a075e1d5a05561b5203304a3101184e0000003310140c45085904430057464142553e3f3a534c325f12492863150a16062b020e4829441140273c0f3825340d,0x4846185c165a05663f45295e25600f1a571c191e4b20212247244f260d62145f016403023d0455065d08530a1b0c510e61101112070000002a311d280b4a5b4c094e595033524d543b5637582765232c1f323934353649382b3a133c153e17402d4241444363,0x49151b5d5f6453653d6651263b224f1e391a4d5e375a4b562e52194e342c0d2823240b20211c09601f5c07581d5405324c33034a500000003512160e470a5b064502594843445740413c55383f6114012a63170c18082d0410002b461342293e113a27360f6225,0x200624a48076641472b60271a111c591e4b204d2223244926512829651661036405043f0657085f0a550c1d0e53101b121314090000002c331f2a0d4c5d4e0b505b5235544f563d58395a185c252e21343b363738013a2d3c153e174019422f44434645630f5e,0x1171d5f16653f6653283d2451203b1c4f60395c4d5830544b50361b192a25260d22231e0b1a215e095a1f5607344e35054c5200000037141810490c5d0847045b0045465942433e573a416455032c63610e4a0a2f0612022d4815442b40133c29381162272e0f,0x402004c6043492d1a291c131e5b204d224f2425260128532a2b652730056407064108590a610c570e1f1055121d1415160b0000002e35212c0f4e5f500d525d54375651583f5a3b5c4a5e096623363d38393a033c2f3e174019424b443146454847631162181b,0x3191f611b66552a3f2653223d1e511a3b5e4f5a32564d52381d18052e280f2425200d1c23600b5c215809365037074e5400000039164a12010e5f0a49065d0247485b444540593c4364576541634b104c0c310814042f0017462d42153e2b3a13622930112c27,0x604024e1a2f1c2b1e15205d224f2451262728032a552c2d65293225380908430a5b0c1b0e5910211257141f1617180d0000003037232e115061520f545f563958535a415c3d5e4c600b6645013f3a3b3c053e314019424b444d4633484700496313624a1d0764,0x54b211b1d2c412855243f20531c3d60515c34584f543a1f4a0730634d2627220f1e251a0d5e235a0b3852390950560000003b184c140310610c01085f0449005d4647425b3e45645965436657124e0e330a1606310219482f4417402d3c15622b32132e292a11,0x80604501c2d2017225f2451265328292a052c572e2f652b34273a413c450c5d0e1d105b12231459162118194a0f0000003239253013521b54115661583b5a555c435e3f604e1a0d664703311e3d3e074033424b444d464f4835004902016315624c1f09640b0a,0x74d231d1f2a57264122551e3f1a535e365a51563c214c0932634f1450241120271c0f60255c0d3a543b0b52580000003d4a4e1605121b0e030a610601025f4849445d4047645b654566592e4310350c180833044b00314619422f3e17622d3415302b2c132829,0xa0806521e192461265328552a2b2c072e593031652d36293c433e3f405f101f125d1425165b18234a4b4c11000000343b273215541d5613581b5a3d5c575e4560411a501c0f66490533202f22094235444d464f48510037020104036317624e210b640d0c470e,0x94f251f212843245720411c5560385c53583e234e0b3463511652123722291e111a275e0f3c563d0d545a0000003f4c501807141d10050c1b080304610001465f4249645d6547665b30452c590e4a0a35064d0233484b44314019622f3617322d2e152a2b2613,0xc0a0854201b28552a572c2d2e09305b3233652f382b3e454041420b4421145f1627185d4a254c4d4e13000000363d293417561f58155a1d5c3f5e5960471a431c521e11660107352231244b2637464f4851005302390403060563196250230d640f0e49106112,0xb51272123265922431e571a3a5e555a4025500d36635318541439104c20131c2960113e583f0f565c000000414e524a09161f12070e1d0a05061b020348614401645f6549665d32472e5b2a450c37084f0435004d4633424b62313819342f30172c2d2815242b,0xe0c0a5622572c592e2f300b325d343565313a2d40474243440d4639486118294a5f4c274e4f5015000000383f2b361958215a175c1f5e41605b1a491c451e542013660309372433264d281d2a5100530255043b06050807634b6252250f64111001121b142316,0xd53292325244520591c3c60575c4227520f3863554a56163b124e0e391e2b1a13405a4111585e0000004350544c0b18211409101f0c07081d0405001b460364616501665f3449305d2c47285b0a510637024f4835444d62333a4b363132192e2f2a17262d2215,0x100e0c58245b3031320d345f363765333c2f42494445460f483b0053022b4c614e29505152170000003a412d384b5a235c195e2160431a5d1c011e472056221566050b392635284f2a1f2c592e550457063d08070a09634d6254271164131203141d1625181b4a,0xf552b2527225b1e3e1a595e442954113a63574c58183d1450103b0c531c15425c43135a600000004552564e0d4a23160b12210e090a1f0607021d4805641b650366613601325f2e492a5d2647083904510037464f62353c4d3833344b30312c19282f2417202d,0x12100e5a2633340f3661383965353e31440146474811003d02550457061b502b525354190000003c432f3a4d5c255e4b60231a451c5f1e0320492258241766070d3b28372a512c212e5b305d3259083f0a090c0b634f6256291364151405161f18274a1d4c2d4e,0x11572d272920401c5b60462b56133c63594e5a4a3f1652123d0e550a3b445e45155c1a000000475458500f4c25180d1423100b0c210809041f0007641d6505661b3803346130012c5f2849245d06530239485162373e4f3a35364d32332e4b2a312619222f1e17,0x1412105c2811381b3a3b65374033460348490013023f04570659085b0a2d5455564b0000003e45313c4f5e27604d1a251c471e6120052201245a261966090f3d2a392c532e23305d325f343536410c0b0e0d635162582b156417160718214a294c1f4e2f501d52,0x13592f292b1e5d1a482d58153e635b505c4c411854143f10570c3d085547175e1c00000049565a52114e274a0f1625120d0e230a0b06210209641f6507661d3a05361b32032e612a01265f2242043b0053623940513c37384f3435304d2c33284b243120194660,0x1614125e2a1d3c3d6539423548050001021504410659085b0a5d0c430e57584d0000004047333e5160291a4f1c271e49201b22072403265c284b660b113f2c3b2e553025325f3461363738133a0d100f6353625a2d17641918094a234c2b4e215031521f542f56,0x155b312b2d1c622f5a1740635d525e4e434a56164112590e3f0a57063d001e00000001585c541350294c111827140f10250c0d0823040b64216509661f3c07381d3405301b2c0328612444205f0255603b42533e393a513637324f2e352a4d2633224b481a4919,0x181614602c3f653b44370007020304170643085b0a5d0c5f0e45100f124f00000042493540531a2b1c511e292001221d24092605285e2a4d660d13412e3d305732273461361b38393a153c1f3e116355625c2f19644b4a0b4c254e2d502352335421563158595a,0x645d332d2f315c1942635f546050454c581843145b10410c59083f0457000000035a5e5615522b4e134a29161112270e0f0a25060d6223650b66213e093a1f3607321d2e052a1b264622611e02173d4455403b3c533839345130372c4f2835244d001c014b1a20,0x6318161a2e3d003902090405061908450a5d0c5f0e6110471211141300000044013742551c2d1e53202b2203241f260b28072a602c4f660f1543303f32593429361b381d3a3b3c173e2140416557625e314b644d4c0d4e27502f52255435562358335a5b5c5146,0x1b31056601120d0e270a0b062502094823440740214c384d1f363c0000003d10550c3b085304390051463742183e353a4e03301d14633328342417202c1c15602f5c13582d5411502b620f1629324f2e192a612647225f1e451a5d5e435a5b56415259643f6557,0x1e1c1a36001f6421205922432401264128072a3f2c052e2f3025000000150211042d064508370a390c0d0e1b103d1213650f180b4e555051521d5417563158335a355c195e5d605f632b623203164d09142938493a273c473e4f403b4257445346344823665b61,0x1d3307010310290c0d0827040b0025460942234e3a4f21383e0000005112570e3d0a55063b02534839444a40373c5005321f1663352a362619222e1e171a315e155a2f5613522d6211182b140f30342c1b2849246120471c5f60455c5d5843545b64416559663f,0x201e1c380223225b2445260328432a092c412e0730313227000000184f13062f08470a390c3b0e0f101d123f141565114a0d50575253541f561958335a355c375e4b605f1a61632d62340521640b162b3a013c293e494051423d4459465548360025665d1b1704,0x1f350903050e0f0a29060d0227480b4425503c51233a40000000533236103f0c57083d0455003b464c42393e520734211863372c38284b243020191c3360175c315815542f62134a2d1611122b2e1d2a01261b22491e611a475e5f5a45565d6443655b66411459,0x22201e3a045d264728052a452c0b2e433009323334290000004a510d18310a490c3b0e3d1011121f1441161765134c0f525954555621584b5a355c375e39604d1a611c1b632f623607236425242d3c033e2b40014253443f465b485700380227665f1d19061508,0x21370b05070c2b080f0429000d4627523e53253c42000000553438301f0e590a3f0657023d484e443b40540936234a63392e3a2a4d2632224b1e351a195e335a17563162154c2f1813142d10112c03281d2401201b1c4960615c47585f6445655d6643165b1241,0x2422203c06492a072c472e0d3045320b3435362b0000004c530f4a2f3e010e3d103f121314211643181965154e11545b565758235a4d5c375e39603b1a4f1c1b1e1d6331623809256427265f2805402d420344554641485d0059023a042966611f4b08170a330c,0x23390d07090a11062b020f4829544055273e4400000057363a32212e050c410859043f0050463d42560b38254c633b303c2c4f2834244d20371c4b60355c19583362174e314a15162f12130e2d2a1f2603221d1e011a1b5e495a616447655f6645185d1443105b,0x2624223e08092e49300f3247340d3637382d0000004e55114c314007423f12411415162318454a4b65175013565d58595a255c4f5e39603b1a3d1c511e1d201f6333623a0b27642928612a012c2f440546574843005f025b043c062b661b214d0a190c350e0310,0x253b0f090b082d0411002b56425729404600000059383c342330072c210a5b06410252483f44580d3a274e633d323e2e512a36264f22391e4d1a375e4b5a35621950334c1718311415102f0c132805241f20031c1d60015c1b6449656166474a5f1645125d0e43,0x282624400a0132113449360f38393a2f0000005057134e33420944314643161718254a474c4d65195215585f5a5b5c275e51603b1a3d1c3f1e53201f22216335623c0d29642b2a1b2c032e0b3007485900450261045d063e082d661d234f0c4b0e371005124114,0x273d110b0d0613022d5844592b42480000005b3a3e362532092e232a07084304540041465a0f3c2950633f344030532c382851243b204f1c39604d5c37624b52354e194a33161712310e150a2f262122051e1f1a035e1d6401651b66494c611847145f10450c5d,0x2a2826420c13360138113a3b3c310000005259155035440b4633480900194a274c494e4f654b54175a615c5d5e2960531a3d1c3f1e412055222124236337623e0f2b642d2c1d2e05300d3203345b0247041b065f08400a2f661f25510e4d103912071443164518,0x293f130d0f042f00465b2d44140000005d3c403827340b30252c09282306560243485c113e2b526341364232552e3a2a53263d22511e3b1a4f5e39624d5437504b4c3518195a3310170c310815240720211c05601f6403651d66014e1b4a49166112470e5f0a45,0x2c2a28440e033a133c3d3e33000000545b175237460d4835000b025d04294e015051654d56195c1b5e5f602b1a551c3f1e41204322572423262563396240112d642f2e1f3007320f340536153849061d08610a420c3166212753104f123b1409164518474a4b4c,0x2b41150f115c485d2f4602000000213e423a29360d32272e0b2a2526090445005e13402d54634338443457303c2c55283f2453203d1c51603b624f5639524d4e374a4b163512190e330a17063122231e071a586405651f6603501d4c01181b144910610c47085f,0x2e2c2a4610153e3f4035000000565d195439480f0037020d045f060108035253654f584b5e1d60611a2d1c571e4120432245245926252827633b6242132f6431302132093411360738173a053c1f0a1b0c440e33662329551251143d160b18474a494c4d4e2b50,0x2d431711135f3148040000006140443c2b380f3429300d2c27280b2425026015422f5663453a463659323e2e572a412655223f1e531a3d6251583b544f50394c4d1837144b10350c1908335e0020091c23640765216605521f4e034a1d1601121b0e490a5a0647,0x302e2c4812414237000000585f4b563b00110239040f066108030a210c5565515a4d601f1a1b1c2f1e59204322452447265b28272a29633d6244153164333223340b361338093a193c073e17401d0e46103566252b571453163f180d4a494c014e4f502d520554,0x2f451913151a060000001b42463e2d3a11362b320f2e292a0d2627220b1744315863473c48385b344030592c432857244120551c3f00535a3d5651523b4e4f4a39164d12370e4b0a35600261331e25640965236607542150054c1f1803141d10010c5c08490462,0x32302e6514390000005a614d003d0213043b0611081b0a050c230e1f10535c4f1a211c1d1e31205b224524472649285d2a292c2b633f6246173364353425360d38153a0b3c4b3e09401942434448123766272d59165518414a0f4c014e035051522f5407565758,0x31474b15460000001d4448402f3c13382d3411302b2c0f2829240d2027335a63173e003a5d3642325b2e452a59264322571e4162555c3f5853543d50514c3b184f1439104d0c371a041b350208640b65256609562352074e214a05161f12030e5e0a01061c1949,0x343230020000005c1b4f5a3f0415063d08130a1d0c070e251021120014511c231e1f2033225d2447264928012a5f2c2b2e2d63411648193564373627380f3a173c0d3e4d400b424b4445463b5e3966292f5b18574a434c114e035005525354315609585965551a,0x171a660000003330002e2f2c2d2a2b282926272425222320211e1f1c1d183116601415121310110e0f0c0d0a0b08090607040502036401484946474445424340413e3f3c3d3a3b383936373435651b19325e5f5c5d5a5b585956575455525350514e4f4c4d4a4b,0x4a5f0000003447324530432e412c3f2a3d283b26392437223520331e31665d185b16591457125510530e510c4f0a4d084b06190417021500134811460f440d420b40093e073c053a03380136491c2f1a2d602b5e295c275a2558235621541f521d501b4e614c65,0x62000000312e192c172a1528132611240f220d200b1e091c071a0560031466122f102d0e2b0c290a27082506230421021f001d481b4661445f425d405b3e593c573a5538533651344f324d304b5e015c495a47584556435441523f503d4e3b4c394a3718351633,0x190217631548134611440f420d400b3e093c073a05380336011a2f602d5e2b5c295a27582556235421521f501d4e1b4c614a5f185d165b1459125710550e530c510a4f084d064b04623449324730452e432c412a3f283d263b2439223720351e331c31,0x484964181516131411120f100d0e0b0c090a070805060304010263302d2e2b2c292a27282526232421221f201d1e1b1c611a5f605d5e5b5c595a57585556535451524f504d4e4b4c194a170047624546434441423f403d3e3b3c393a37383536333431322f] (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem tri_127 : ∃ τ : Fin 127 → Equiv.Perm (Fin 127), TriRot (fun i j => i ≠ j ∧ i.val + 1 ≠ j.val ∧ j.val + 1 ≠ i.val) τ :=
  CycSeven.pathRows 127 [0x1f77413b765d567b3d6e206a59667262575e751e551a73165312710e510a6f064f7a6d7805745b701d6c39681b643760195c351c171833141510310c13082f7c117d2d7e0f522b4e0d4a29460b42273e093a25360732232e5a2a2126043f79584d546b504b4c694849446740473c653845346330432c610224035f22280000,0x5e5c1e223c49040f060b08070a5d0c590e75107712791421165b18171a191c1b7b6f7a580347566d243b266b28392a692c372e0530293211340d360938203a657e151d573e53404f42714435462348254a274c4b4e1f502b525554517d4d5a783f5f7c61606362136433663d68316a456c2f6e43702d724174737667000000,0x5d79433d3f7b2170226c5b6874645960775c571c751855147310530c7108517a6f5a4f7620721f6e3b6a1d6639621b5e371e191a35161712330e150a317c137d2f7e11542d500f4c2b480d4429400b3c273809342530002c23280641785f58566d524d4e6b4a4b466942493e673a47366532452e6304260561242a00000007,0x605e5c243e11080d0a090c5f0e5b107712791421162318011a191c1b1e1d7b717a204149586f263d286d2a3b2c6b2e393007322b3413360f380b3a223c677e171f59405542514473463748254a274c294e4d505d522d545756537d4f004b06617c63626564156635683f6a336c476e317045722f7443767578690000005a05,0x5f21453f4172246e016a76665b62795e591e771a57167512550e730a537a710051586f745d703d6c1f683b641d60395c1b1c371819143510170c337c157d317e13562f52114e2d4a0f462b420d3e293a0b362732022e252a084320615a7b23544f506d4c4d486b444b40693c4938673447306506280763262c000000097822,0x62605e26400f0c0b0e61100112791421162318251a031c1b1e1d5c1f7b737a2243637c71283f2a6f2c3d2e6d303b3209342d361538113a0d3c243e697e195d5b42574453467548394a274c294e2b504f525f542f565958557d51024d08130a656467661768376a416c356e4970337247743176457877206b00000000074b5a,0x612347414370036c7868016421605b5c791c591877145710750c557a7302535a715651723f6e5d6a3d661f623b5e1d1e391a1b163712190e357c177d337e1558315413502f4c11482d440f402b3c0d3829340430272c0a452263007b257426526f4e4f4a6d464d426b3e4b3a6936493267082a0965282e0000000b2024765f,0x64626028420d106312031421162318251a271c051e1d5c1f5e5d7b757a2445657c6766412c712e3f306f323d340b362f38173a133c0f3e26406b7e1b5f014459465548774a3b4c294e2b502d525154615631585b5a577d53044f0a150c110e6968196a396c436e37704b72357449763378472079226d00000002094d00732a,0x63254943456e206a03662362015e211e5b1a79165912770e577a750455007358535471705f6c3f685d643d601f5c3b1c1d1839141b10377c197d357e175a33561552314e134a2f4611422d3e0f3a2b360632292e0c472465027b277628720550514c6f484f446d404d3c6b384b34690a2c0b672a300000000d222678617441,0x6664622a44651405162318251a271c291e075c1f5e5d605f7b777a2647677c69686b6a7330413271343f360d38313a193c153e114028426d7e1d6103465b48574a794c3d4e2b502d522f5453566358335a0100597d5506510c170e13100f121b6c3b6e457039724d7437764b783520492221246f000000040b4f02752c432e,0x65274b45476c056825640360235c011c21185b147910597a77065702755a55567352536e416a5f663f625d5e3d1e1f1a3b161d12397c1b7d377e1900355817543350154c314813442f40113c2d3808342b300e492667047b29782a740770224e714a51466f424f3e6d3a4d366b0c2e0d692c320000000f2428206376437261,0x6866642c460718251a271c291e2b5c095e5d605f62617b797a2849697c6b6a6d6c1d6e4334733641380f3a333c1b3e174013422a446f7e1f630548014a594c214e3f502d522f5431565558655a350003025b7d5708530e19101512111467163d7047723b744f7639784d2037224b24232671000000060d5104772e45307532,0x67294d47496a27660562255e031e231a011621125b7a790859047700575875545550736c616841645f603f5c5d1c3d181f143b7c1d7d397e1b02375a19563552174e334a15463142133e2f3a0a362d32104b2869067b2b202c760972246e074c5348714451406f3c4f386d0e300f6b2e3400000011262a2265784574637043,0x6a68662e48271c291e2b5c2d5e0b605f626164637b217a2a4b6b7c6d6c6f6e1f703f727538433a113c353e1d40194215442c46717e5d65074a034c5b4e235041522f5431563358575a670037020504017d590a55101b12171413166918091a49743d7651783b204f2239244d26252873000000080f53067930473277344536,0x692b4f494b6807642760055c251c03182314017a210a5b067902595a77565752754e556a43666162415e5f1e3f1a5d163d7c1f7d3b7e1d0439001b5837541950354c174833441540313c0c382f34124d2a6b087b2d222e780b742670096c294a73465342713e513a6f1032116d303600000013282c24672047766572456e63,0x6c6a68304a2b5c2d5e2f600d6261646366657b237a2c4d6d7c6f6e71705d7241744b76453c133e37401f421b4417462e48737e5f67094c054e01502552435431563358355a5900690239040706037d5b0c57121d14191615186b1a0b1c291e3f7853203d2251243b264f28272a750000000a1155082132493479364738773a,0x6b2d514b4d662962075e271e051a2516037a230c010821045b00795859547750574c756863644360615c411c5f183f7c5d7d3d7e1f063b021d5a39561b52374e194a35461742333e0e3a3136144f2c6d0a7b2f2430200d7628720b6e2b6a094855447340533c711234136f3238000000152a2e266922497867744770656c45,0x6e6c6a324c2f6031620f6463666568677b257a2e4f6f7c717073725f7443764d784120154039425d441d461948304a757e61690b4e07500352275445563358355a37005b026b043b060908057d010e59141f161b18171a6d1c0d1e2b5c2d5e55223f2453263d28512a292c770000000c13570a23344b362138493a793c473e,0x6d2f534d4f640960295c071c2718057a250e030a23060102215a5b567952594e774a57664562635e431e611a417c5f7d3f7e5d083d041f003b581d5439501b4c374819443540103c333816512e6f0c7b312632220f782a740d702d6c0b682b467542553e7314361571343a000000172c30286b244b2069764972676e476a65,0x706e6c344e336411666568676a697b277a3051717c73727574617645784f20432257243b445f461f481b4a324c777e636b0d500952055429564758355a3700390201046d063d080b0a077d03105b165d181d1a191c6f1e0f5c2d5e2f603162412655283f2a532c2b2e790000000e15590c25364d38233a4b3c213e49401742,0x6f31554f51622b5e091e291a077a2710050c250803042300015821545b50794c594877646560455c631c437c617d417e5f0a3f065d023d5a1f563b521d4e394a1b463742123e353a185330710e7b3328342411202c760f722f6e0d6a2d660b4457407516381773363c000000192e322a6d264d226b784b746970496c676847,0x72706e36501368676a696c6b7b297a3253737c7574777663784720512245245926432861485d4a1d4c344e797e656d0f520b5407562b58495a370039023b0403066f083f0a0d0c097d051201185f1a1f1c1b1e715c115e2f60316233643566572a412c552e2d302100000010175b0e27384f3a253c4d3e23404b4219443d46,0x7133575153600b5c2b1c097a2912070e270a05062502035a23560152214e5b4a79465962475e651e457c637d437e610c41085f043f005d583d541f503b4c1d4839441440373c1a553273107b352a362613222e78117431700f6c2f680d642d4277183a1975383e0000001b30342c6f284f246d204d766b724b6e696a496667,0x7472703852696c6b6e6d7b2b7a3455757c7776797865204922532447265b28452a592c5f4c1f4e3650217e676f11540d5609582d5a4b0039023b043d060508710a410c0f0e0b7d0714031a611c5d1e1d5c735e13603162336435663768156a432e57302f322300000012190110293a513c273e4f4025424d441b463f48634a,0x73355953555e2d1e0b7a2b140910290c070827040500255803542350014c21485b447960675c477c657d457e630e430a610641025f5a3f565d523d4e1f4a3b461642393e1c573475127b372c38281524302013763372116e316a0f662f620d1a3c1b773a400000001d32362e712a51266f224f786d744d706b6c4b68696449,0x7674723a546d706f7b2d7a3657777c7978212067224b2455264928012a472c5b2e45305d503852237e697113560f580b5a2f004d023b043d063f08070a730c430e11100d7d0916051c631e5f5c1f5e75601562336435663768396a176c6b6e5932313425000000141b03122b3c533e2940514227444f461d48414a654c614e,0x75375b55575c0d7a2d160b122b0e090a70060702275a05562552034e234a0146211c3e5e497c677d477e6510450c63084304610041585f543f505d4c3d4818443b401e593677147b392e3a2a1726322215783574131d336c116831640f602f29793c420000001f343830732c5328712451206f764f726d6e4d6a6b664b6269,0x7876743c56717b2f7a3859797c2120232269244d2657284b2a032c492e013047325b343a54257e6b731558115a0d0031024f043d063f08410a090c750e451013120f7d0b18071e655c615e5d607762176435663768396a3b6c196e6d706f72333627000000161d05142d3e55402b425344294651481f4a434c674e63505f52,0x77390157593e2f180d142d100b0c2b0809042900075827540550254c0348231e401f217c697d497e6712470e650a45066302435a615641525f4e3f4a1a463d427a5b3879167b3b303c2c19283424172037761572356e136a33661162315e0f5c440000005d363a32752e552a73265322717851746f704f6c6d684d646b604b,0x2078763e7e31583a5b217c232225246b264f28592a4d2c052e4b300332493401363538271f6d75175a13000f02330451063f08410a430c0b0e771047121514117d0d1a095c675e63605f62796419663768396a3b6c3d6e1b706f727174737b7a000000182907162f4057422d4455462b48534a5d4c454e6950655261543c56,0x793b03595b1a0f162f120d0e2d0a0b062b02095a29560752274e054a255c425d2340467d4b7e69144910670c470865044500635843546150414c1c483f445e013a21187b3d323e2e1b2a36261922397817743770156c356813643360117a310000005f383c347730572c75285524732053767172516e6f6a4f666d624d7c6b,0x227a78401d3c01237c252427266d28512a5b2c4f2e07304d3205344b360338373a2b1c6f7719001502110435065308410a430c450e0d10791249141716137d0f5c0b5e69606562616421661b68396a3b6c3d6e3f701a7271747376757b330000005a5d0918314259442f4657482d4a554c5f4e47506b52675463563e58297e,0x3f5b5f1d7d00255879543d501b4c3b4819443940173c373815343530132c3328117c317b0152024e774a56467542593e733a57367132552e6f2a53266d7a51766b724f6e696a4d6667624b5e651e491a63164712610e4522062343040a0000000f7e2f700d6c2d680b642b60095c291c071827140510780c0308245d5a4174,0x42403e041e7623657451061d084f0a1b0c4d0e191025120b1431162d18291a021c497e2f262b28272a412c772e59305b32013403367938373a393c3b7b537a005d437c454447463348154a1f4c134e6350115261540f565f58575a4b000000353d755c715e6d605562176405660768096a696c3f6e0d7073726f7d6b786724,0x4101611f5d5a02563f521d4e3d4a1b463b42193e393a17363732152e352a137c337d11540450794c584877445b40753c593873345730712c55286f7a53786d7451706b6c4f6869644d60675c4b1c6518491463104724082545060c000000277e31720f6e2f6a0d662d620b5e2b1e091a29160712200e050a265f0043767b03,0x444240065c677653081f0a510c1d0e4f101b1227140d1633182f1a2b1c041e4b7e373f2d2a292c432e79305b32013403360538213a393c3b3e3d7b557a025f457c47464948354a174c5d4e15506552135463561158615a59004d0000007825775e73606f62576419660768096a0b6c6b6e41700f727574717d6d2069263128,0x4303635d5f5841541f503f4c1d483d441b403b3c193839341730372c157c357d137e3352214e5a4a79460142773e5b3a75365932732e572a717a55206f7653726d6e516a6b664f62695e4d1e671a4b16651249260a2747080e000000290004741170316c0f682f640d602d5c0b1c2b1809142210070c28610245787b055606,0x464442085e550a5d0c530e1f1051121d1429160f18351a311c2d1e065c4d7e394179602b2e45302132013403360538073a233c3b3e3d403f7b577a0461477c49484b4a374c194e5f501752675415566558135a63005b024f000000202769787562716459661b68096a0b6c0d6e6d70437211747776737d6f226b28332a2f2c,0x4505655f61565d52414e1f4a3f461d423d3e1b3a3b361932392e177c377d157e35761350004c214803447940013c77385b347530592c737a5722717855746f70536c6d6851646b604f5c691c4d1867144b280c29490a100000002b02065a4372336e116a31660f622f5e0d1e2d1a0b162412090e2a630447207b0758085423,0x4846440a605f0e55105d1253141f162b18111a371c331e2f5c085e4f7e3b43216277644732233403360538073a093c253e3d403f42417b597a0663497c4b4a4d4c394e1b506152195469561758675a1500650201045100000022296b20570c73665b681d6a0b6c0d6e0f706f72457413767978757d71246d2a352c312e2d30,0x47076761635443505d4c41481f443f401d3c3d381b343b30197c397d177e37781574354e234a05462142033e793a013677325b2e757a5924732057767172556e6f6a53666d62515e6b1e4f1a69164d2a0e2b4b0c120000002d04080045585f70136c3368116431600f5c2f1c0d1826140b102c650649227b095a0a56255202,0x4a48460c6257125f1455165d182d6e131c391e355c315e0a60517e3d4523647966756825360538073a093c0b3e27403f424144437b5b7a08654b7c4d4c4f4e3b501d5263541b566b58195a690017026704030653000000242b6d22590e6110016a1a6c0d1f0f7011727174477615782120777d73266f2c372e33302f324934,0x4909696365525f4e434a5d4641421f3e3f3a1d363d321b7c3b7d197e392017763772154c074823440540213c033879340130777a5b267522597873745770716c55686f6453606d5c511c6b184f2c102d4d0e140000002f060a02475a6156456e356a13663362115e311e0f1a28160d122e67084b247b0b000c582754045025,0x4c4a480e64611657185f1a2f1c151e3b5c375e33600c62537e3f4725662168776a036c073a093c0b3e0d40294241444346457b017a0a674d7c4f4e51503d521f5465561d586d5a1b006b0219046906050855000000262d6f245b10631259145d6e0f70117213747376497817202322797d7528712e3930353231344b362738,0x4b0b6b656750454c5f4843445d40413c1f383f341d7c3d7d1b7e3b22197839741770374a25460742233e053a21360332797a012877245b2075765972736e576a716655626f5e531e6d1a512e122f4f101600000031080c04490063584754616c156835641360335c111c2a180f1430690a4d267b0d020e5a29560652274e09,0x4e4c4a1066591a611c311e175c3d5e396035620e64557e41492768236a796c056e5f700b3e0d400f422b4443464548477b037a0c694f7c515053523f545d5667581f5a6f001d026d041b066b08070a57000000282f7126011265145b16631811721374157675784b2019222524217d772a73303b32373433364d38293a093c,0x4d0d6d67694e614a45465f42433e5d3a41361f7c3f7d1d7e3d241b203b761972396e174809442540073c23380534217a032a7926012277785b747570596c736857647160555c6f1c53301431511218000000330a0e064b02655a49566352476a37661562355e131e2c1a1116326b0c4f287b0f0410002b58085429500b4c27,0x504e4c1268631e335c195e3f603b6237641066577e434b296a256c216e0770617213740f4211442d464548474a497b057a0e6b517c5352555441565f58695a5d0071021f046f061d086d0a090c590000002a317328031467160118651a5b1c1576177877204d221b242726237d792c75323d34393635384f3a2b3c0b3e0d40,0x4f0f6f696b4c4748614445405f3c43385d7c417d1f7e3f261d223d781b743b70196c39462742093e253a0736237a052c212803247920017677725b6e756a59667362575e711e5532163353141a000000350c10084d0467004b5865544950636817643760155c2e1c1318346d0e512a7b110612022d5a0a562b520d4e294a0b,0x52504e146a355e1b6041623d6439661268597e454d2b6c276e2370097263741576177813462f48474a494c4b7b077a106d537c555457564358615a6b005f0273045d0671081f0a6f0c0b0e5b0000002c33752a05166918031a671c011e655c192079224f241d262928257d212e77343f363b38373a513c2d3e0d400f421144,0x5111716b6d4a63464742613e453a5f7c437d5d7e41281f243f201d763d721b6e3b6a19440b40273c0938257a072e232a05262122037879740170776c5b6875645960735c5734183555161c000000370e120a4f0669024d5a67564b52654e49663962175e301e151a366f10532c7b130814042f000c582d540f502b4c0d4829,0x545250166c1d6243643f663b68146a5b7e474f2d6e297025720b746576177819201b22314a494c4b4e4d7b097a126f557c57565958455a63006d02610475065f08730a5d0c710e0d10010000002e35772c07186b1a051c691e035c675e3760212451261f282b2a277d2330793641383d3a393c533e2f400f42114413461548,0x5313736d6f4849446340473c617c457d5f7e432a5d2641221f783f741d703d6c1b683b42293e0b3a277a0930252c07282324052021760372796e016a77665b62755e59361a3757181e0000003910140c51086b044f0069584d5467504b4c65641960325c171c387112552e7b150a160631020e5a2f5611522d4e0f4a2b460d,0x565452186e456641683d6a166c017e49512f702b7227740d76677819201b221d2423264b4e4d504f7b0b7a1471577c59585b5a470065026f0463067708610a750c5f0e73100f12030000003037792e091a6d1c071e6b5c055e696039621f6453285d2a2d2c297d25322138433a3f3c3b3e55403142114413461548174a334c,0x5515756f71466542493e637c477d617e452c5f2843245d2041761f723f6e1d6a3d661b400d3c297a0b32272e092a25260722237805742170036c7968016477605b381c39591a5c0000003b12160e530a6d0651026b5a4f5669524d4e674a4b62345e191e3a731457307b170c180833041000315813542f50114c2d480f442b,0x5856541a70436a3f6c186e037e4b5331722d7429760f7869201b221d241f262528552a4f52517b0d7a1673597c5b5a01004902670471066508790a630c770e61107512111405000000323921300b1c6f1e095c6d5e07606b623b645d6647685f2c2f2e2b7d2734233a453c413e3d405742334413461548174a194c354e4d50,0x5717777173444b40657c497d637e472e612a45265f2243785d7441701f6c3f681d64363e2b7a0d3429300b2c27280924252007762372056e216a03667962013a1e3b5b1c5e0000003d141810550c6f0853046d0051586b544f50694c4d4867601b5c3c751659327b190e1a0a35061202335a15563152134e2f4a11462d420f,0x5a58561c72416e1a70057e4d5533742f762b7811206b221d241f265d28272a572c612e537b0f7a18755b7c010003024b0469067308670a210c650e791063127714131607000000343b23320d1e715c0b5e6f6009626d643d665f68496a456c31302d7d2936253c473e43403f42594435461548174a194c1b4e37504f525154,0x591979737542677c4b7d657e4930632c4728612445205f7643725d6e416a1f6638621d7a0f362b320d2e292a0b262722097825740770236c05682164033c5c3d011e600000003f161a12570e710a55066f02535a6d5651526b4e4f4a69464d5e3e77185b347b1b101c0c370814043500175833541550314c13482f4411402d,0x5a581e741c72077e4f57357631782d2013226d241f265d285f2a292c592e63303332117a1a77017c030205044d066b08750a690c230e6710211265147916151809000000363d25340f5c735e0d6071620b646f663f68616a4b6c476e43702f7d2b38273e4940454241445b463748174a194c1b4e1d50395251545356557b,0x5b1b2175777c4d7d677e4b32652e492a63264722617845745f70436c5d683a641f6040382d340f302b2c0d2829240b2027760972256e076a2366053e5e3f035c6200000041181c145910730c5708710455006f5853546d50514c6b484f4469791a01367b1d121e0e390a16063702195a35561752334e154a314613422f7a11,0x2007a5c5a097e5159377833202f2215246f265d285f2a612c2b2e5b3065323534317d1c79037c050407064f086d0a770c6b0e25106912231467162118171a0b000000383f2736115e75600f6273640d667168416a636c4d6e497045721e742d3a29404b42474443460148394a194c1b4e1d501f523b5453565558577b1376,0x11d23771c7d697e4d3467304b2c65284924632047766172456e5f6a3c665d6242211f3611322d2e0f2a2b260d2229780b742770096c256807406041055e64000000431a1e165b12750e590a73065702715a55566f52534e6d4a51466b7c4f03387b79145c103b0c180839041b00375819543550174c33481544317a133a2f,0x402005e78535b392035223124172671285f2a612c632e2d30013267343736337d2f3c057c07060908510a6f0c790e6d1027126b1425166918231a191c0d0000003a41293813607762116475660f68736a436c656e4f704b7247745c760b7e2b424d4449464548034a3b4c1b4e1d501f525d543d565558575a597b157a1e21,0x31f2579217e4f3669324d2e672a4b266522497863744770616c3e685f6444231e053a342f30112c2d280f242b200d7629720b6e276a09426243076066000000451c5c18011477105b0c7508590473005758715455506f4c53486d7c517d6b7b5d165e123d0e1a0a3b061d02395a1b563752194e354a1746337a153c313813,0x6040260203b22372433261928732a612c632e65302f32033469363938357d313e2d4409080b0a530c710e21106f1229146d1627186b1a251c1b1e0f0000003c432b3a1562796413667768116a756c456e677051724d7449765e780d7e55014f464b48474a054c3d4e1d501f525d545f563f58575a59005b7b177a5c23077c,0x55d272123386b344f30692c4d2867244b2065764972636e406a616646255c073c7b5f32132e2f2a11262d220f782b740d70296c0b446445096268000000471e5e1a03167912010e770a5b067502595a73565752714e554a6f7c537d6d7e511860143f101c0c3d081f043b001d5839541b50374c1948357a173e333a153631,0x806046222392635281b2a752c632e65306732313405366b383b3a377d33402f4651480d0c550e7310231271142b166f18291a6d1c271e1d5c110000003e452d3c176421661568796a136c776e4770697253744f764b7860200f7e57033d244d4a494c074e3f501f525d545f566158415a59005b02017b197a5e25097c0b0a,0x75f2923253651326b2e4f2a69264d2267784b746570426c636848275e093e7b611a6230312c13282f2411202d760f722b6e0d4666470b646a000000495c601c051821140310790c010877045b00755859547350574c717c557d6f7e533a6d1641121e0e3f0a5d063d021f5a3b561d52394e1b4a377a1940353c1738333415,0xa08066424372a1d2c772e653067326934333607386d3a3d3c397d35423148534a4f4c57107512251473162d18711a2b1c6f1e295c1f5e1300000040472f3e19662368176a216c156e797049726b74557651784d206222117e59053f263b284b4e095041525d545f566158635a43005b020104037b1b7a60270b7c0d0c0f0e,0x9612b2527346d30512c6b284f2469204d766772446e656a4a29600b407b631c6418432e152a312613222f7811742d700f4868490d666c0000004b5e621e071a23160512210e030a79060102775a5b567552594e737c577d717e553c6f3853145c10410c5f083f045d003d581f543b501d4c397a1b42373e193a3536173233,0xc0a0866261f2e7930673269346b363538093a6f3c3f3e3b7d3744334a554c514e4d507714271675182f1a731c2d1e715c2b5e5d6015000000424931401b68256a196c236e177021724b746d76577853204f226424137e5b0741283d2a392c0b5243545f566158635a6500450201040306057b1d7a62290d7c0f0e11105912,0xb632d272932532e6d2a51266b224f7869744670676c4c2b620d427b651e661a45165e2c33281524312013762f72114a6a4b0f686e0000004d60645c091c251807142310050c210803047900015877545b50757c597d737e573e713a55366f12430e610a41065f023f5a5d563d521f4e3b7a1d4439401b3c37381934353017,0xe0c0a6828213269346b366d38373a0b3c713e41403d7d3946354c574e53504f520d542918771a311c751e2f5c735e2d605f6217000000444b33421d6a276c1b6e2570197223744d766f785920552251246626157e0109432a3f2c3b2e5d3045566158635a65006702470403060508077b1f7a642b0f7c111013125b147916,0xd652f292b306f2c53286d2451206b764872696e4e2d640f447b675c681c47186014452a1726332215783174134c6c4d116a700000004f62665e0b1e271a09162512070e230a05062102035a79560152777c5b7d757e5940733c573871345510630c4308610441005f583f545d503d7a1f463b421d3e393a1b363732192e35,0x100e0c6a2a6b366d386f3a393c0d3e734043423f7d3b48374e5950555251540f564758791c331e775c315e75602f62616419000000464d35441f6c296e1d7027721b7425764f7871205b22572453266828177e030b452c412e3d305f322334635a65006702690449060508070a097b5d7a662d117c13121514011621182b1a,0xf67312b2d2e552a6f2653226d784a746b70502f6611467b695e6a1e491a621647126528352417203376154e6e4f136c72000000516468600d5c291c0b1827140910250c07082304050021580354797c017d777e5b42753e593a73365732710e450a63064302615a41565f523f7a5d483d441f403b3c1d3839341b30372c19,0x12100e6c2c6f3a713c3b3e0f4075424544417d3d4a39505b52575453561158495a6500355c795e33607762316463661b000000484f37465d6e2b701f7229741d762778512073220124592655286a2a197e050d472e43303f32613425366d38670269046b064b08070a090c0b7b5f7a682f137c151417160318231a2d1c211e,0x1169332d2f2c712855246f204c766d7252316813487b6b606c5c4b1c64184914671047261922357817507051156e7400000053666a620f5e2b1e0d1a29160b12270e090a25060702235a0556217c037d797e014477405b3c753859347330570c65084504630043586154417a5f4a3f465d423d3e1f3a3b361d32392e1b2a37,0x1412106e2e733e3d40114277444746437d3f4c3b52015459565558135a4b0067026904216035627964336665681d0000004a5139485f702d725d742b761f7829205322752403265b28572a6c2c1b7e070f493045324134633627386f3a713c6b066d084d0a090c0b0e0d7b617a6a31157c17161918051a251c2f1e235c375e,0x136b352f312a572671224e786f7454336a154a7b6d626e5e4d1e661a4b166912490e672437201952725317707600000055686c6411602d5c0f1c2b180d1429100b0c2708090425000758237c057d217e03467942013e773a5b367532592e730a47066502455a6356437a614c41485f443f405d3c3d381f343b301d2c39281b,0x16141270303f42134479464948457d414e3d5403565b58575a15004d0269046b066d08376421663568676a1f0000004c533b4a61722f745f762d785d202b22552477260528012a592c6e2e1d7e09114b32473443366538293a713c733e75406f0a4f0c0b0e0d100f7b637a6c33177c19181b1a071c271e315c255e39602362,0x156d3731332873245020717656356c174c7b6f6470604f5c681c4d186b144b10690c49221b547455197278000000576a6e6613622f5e111e2d1a0f162b120d0e290a0b062702095a257c077d237e054821440340793c013877345b30752c5908670447006558457a634e434a614641425f3e3f3a5d363d321f2e3b2a1d2639,0x1816147232154621484b4a477d43503f560558015a590017024f046b066d086f0a710c2368376a696c5d0000004e553d4c6374317661782f205f222d2457267928072a032c5b2e70301f7e0b134d3449364538673a2b3c733e754077424144510e0d100f12117b657a6e35197c1b1a1d1c091e295c335e27603b6225643966,0x176f393335265222737858376e194e7b71667262515e6a1e4f1a6d164d126b0e4b0a695676571b7420000000596c706815643160135c2f1c11182d140f102b0c0d0829040b00277c097d257e074a23460542213e033a79360132772e5b2a75064902675a477a6550454c634843446140413c5f383f345d303d2c1f283b241d,0x1a18167434234a4d4c497d45524158075a03005b02190451066d086f0a710c730e5310396c6b6e5f00000050573f4e657633786320312261242f265928212a092c052e013072325d7e0d154f364b38473a693c2d3e754077427944434617480f121114137b677a70371b7c1d1c1f1e0b5c2b5e356029623d6427663b68256a,0x19713b35372475205a39701b507b7368746453606c5c511c6f184f146d104d0c6b084b591d76220000005b6e726a17663362155e311e131a2f1611122d0e0f0a2b060d02297c0b7d277e094c254807442340053c213803347930012c772854046900497a6752474e654a45466342433e613a41365f323f2e5d2a3d261f5878,0x1c1a1876364f4e4b7d4754435a0900050201041b0653086f0a710c730e7510551211146d7061000000525941506778352065223324632631285b2a232c0b2e0730033274345f7e0f1751384d3a493c6b3e2f407742794421464548194a254c1316157b697a72391d7c1f1e5d5c0d5e2d6037622b643f6629683d6a276c3b6e,0x1b733d3739227a3b721d527b756a766655626e5e531e711a51166f124f0e6d0a4d066b00240000000170746c196835641760335c151c311813142f10110c2d080f042b7c0d7d297e0b4e274a09462542073e233a05362132032e792a562677024b7869544950674c474865444540633c4338613441305f2c3f285d5a205b1f,0x1e1c1a78384d7d495645000b02070403061d08550a710c730e7510771257141316151863000000545b435269203722672435266528332a012c252e0d30093205347636617e1119533a4f3c4b3e6d403142794421462348474a1b4c274e5150177b6b7a743b1f7c5d5c5f5e0f602f6239642d6641682b6a3f6c296e3d706f72,0x7c7b3f393b3d741f5470776c786857647560555c731c5318711451106f0c4f086d044d0000000372766e1b6a37661962355e171e331a15163112130e2f0a11062d7a0f7d2b7e0d50294c0b4827440940253c073823340530212c58287924021d6b564b52694e494a67464742653e453a63364332612e412a5f0022015d2026,0x7b1e1c203a4b0047020d04090605081f0a570c730e75107712791459161518171a19000000560145546b22392469263728672a352c032e27300f320b3407367838637e131b553c513e4d406f42334421462348254a494c1d4e295053524f7d6d7a763d5d7c5f5e6160116231643b662f68436a2d6c416e2b703f7271746558,0x213d057e011831140f102f0c0d082d040b002b5809542950074c275e445f2542480000006b164b12690e490a67064702655a45566352434e1e4a414660033c231a7b3f3440301d2c38281b243b2019763972176e376a15663562137a331c113e613a1f367932592e772a57267522557873745370716c51686f644f7c6d7d4d,0x2422204200257c272629286f2a532c012e513009324f3407364d38053a393c2d0000001b02170413063708550a430c450e47100f1221144b161918157d111e0d606b626764636623681d6a3b6c3d6e3f7041721f7473767578777b357a3e031c5f0b1a33445b463148594a2f4c574e615049526d5469566558405a2b7e7179,0x233f070103161112310e0f0a2f060d022d5a0b562b52094e2960466127444a00000063184d146b104b0c6908490467004758655445505c4c434862053e251c7b413642321f2e3a2a1d263d221b783b741970396c17683764157a351e131a333c403821345b30792c59287724572075765572736e536a7166517c6f7d4f7e6d,0x262422440229282b2a712c552e033053320b34513609384f3a073c3b3e2f0000001e6119061508390a570c450e47104912111423164d181b1a177d135c0f626d6469666568256a1f6c3d6e3f70417243745d7675787720797b377a4005277c0d1c35460148334a5b4c314e595063524b546f566b58675a42002d7e73211d04,0x2541090305143310110c31080f042f000d582d540b502b62486329464c000000653e42166d124d0e6b0a4b066902495a675647525e4e454a640740271e7b433844345d303c2c1f283f241d203d761b723b6e196a3966177a375c151c3518133a23360132212e5b2a79265922777857747570556c7368537c717d517e6f1a4f,0x28262446042d2c732e5730053255340d3653380b3a513c093e3d40310000005c630f1e170a3b0c590e471049124b14131625184f1a1d1c197d155e11646f666b68676a276c5d6e3f704172437445765f7877207922217b397a4207297c2b2a3748034a354c014e33505b5265544d5671586d5a690044022f7e75231f061b08,0x27430b050712130e330a110631020f5a2f560d522d644a652b484e0000006740443c25144f106d0c4d086b044b00695849546050474c660942295c7b453a46365f323e2e5d2a41261f223f781d743d701b6c3b68197a395e171e371a1516353803342330012c21285b24792059767772576e756a557c737d537e711c51186f,0x2a2826480675305932073457360f38553a0d3c533e0b403f42330000005e65115c394a3d0e5b1049124b144d161518271a511c1f1e1b7d1760136671686d6a696c296e5f704172437445764778612079222124237b3b7a44092b7c2d2c2f2e054c374e03503552015467564f58735a6f006b024604317e77255d081d0a190c,0x29450d070910350c13083304110031580f542f664c672d4a500000006942463e273a05126f0e4f0a6d064d026b5a4b566252494e680b442b5e7b473c4838613440305f2c43285d2441201f763f721d6e3d6a1b7a3b60195c391c1718371415362532032e232a012621225b7879745970776c577c757d557e731e531a711651,0x2c2a284a085b3409365938113a573c0f3e55400d424144350000006067135e3b4c074e01124b144d164f18171a291c531e5d5c1d7d19621568736a6f6c6b6e2b7061724374457647784920632221242326257b3d7a460b2d7c2f2e3130773239500552375403566958515a750071026d044806337e79275f0a1f0c1b0e3f10,0x2b470f090b0e150a35061302335a115631684e692f4c520000006b444840293c07382710510c6f084f046d004d5864544b506a0d462d607b493e4a3a63364232612e452a5f2643225d7841741f703f6c1d7a3d621b5e3b1e191a3916171237340530252c03282324012021765b72796e597c777d577e755c551c7318531471,0x2e2c2a4c0a0b385b3a133c593e114057420f44434637000000626915603d4e09503b524d164f18511a191c2b1e555c5f5e1f7d1b64176a756c716e6d702d7263744576477849204b22652423262528277b3f7a480d2f7c31303332793401360754395605586b5a5300770273046f064a08357e2129610c5d0e1d1041120314,0x2d49110b0d0c3708150435001358336a506b314e540000006d464a422b3e093a2936070e710a51066f024f5a66564d526c0f482f627b4b404c3c653844346330472c612845245f2043765d72416e1f7a3f641d603d5c1b1c3b18191439101732272e052a252603222378017421705b7c797d597e775e571e751a5516731253,0x302e2c4e0c013c153e5b40134259441146454839000000646b17623f500b523d540956511a531c1b1e2d5c575e61605d7d1d66196c776e73706f722f746576477849204b224d2467262528272a297b417a4a0f317c33323534213603380d3a3b58075a6d0055027904750671084c0a377e232b630e5f101f12431405164f18,0x2f4b130d0f0a17063702155a356c526d3350560000006f484c442d400b3c2b380934290c53087104510068584f546e114a31647b4d424e3e673a46366532492e632a4726612245785f7443705d7a41661f623f5e1d1e3d1a1b163b12190e3930072c27280524252003762372017c217d5b7e7960595c771c57187514551073,0x32302e500e1740014215445b461348474a3b000000666d196441520d543f560b583d5a551e1d5c2f5e596063625f7d1f681b6e7970757271743176677849204b224d244f266928272a292c2b7b437a4c11337c353437362338053a0f3c033e09006f02570421067708730a4e0c397e252d651061125d1445160718511a531c,0x314d150f110839041700376e546f355258000000714a4e462f420d3e2d3a0b362b32090a730653026a5a515670134c33667b4f445040693c483867344b30652c492863244720617645725f7a43685d6441601f5c3f1c1d183d141b103b0c192e292a0726272205782574037c237d017e21625b5e791e591a77165712750e55,0x3432305210034417460148154a494c3d000000686f1b6643540f5641580d5a3f000b021f5e31605b626564617d5d6a1d70217277747376337869204b224d244f2651286b2a292c2b2e2d7b457a4e13357c37363938253a073c113e05401942710459062308790a750c500e3b7e272f671263145f164718091a531c551e575c,0x334f171113061902395a567137541a000000734c504831440f402f3c0d382d340b302b0855046c00535872154e35687b514652426b3e4a3a69364d32672e4b2a6526492263784774617a456a5f6643625d5e411e1f703f161d123d0e1b0a3b2c0928292407202776057c257d037e23640160215c5b1c791859147710570c75,0x36343254121948034a174c4b4e3f0000006a711d6845561158435a0f0041020d047306336201646766637d5f6c1f7223747976757835206b224d244f265128532a6d2c2b2e2d302f7b477a5015377c39383b3a273c093e134007421b4405465b08250a210c770e52103d7e2931691465166118491a0b1c551e575c595e5d60,0x3551191315043b725873395600000000294e524a33461142313e0f3a2f360d322d2e0b067502555a741750376a7b534854446d404c3c6b384f3469304d2c67284b2465204976637a476c616845645f60435c5d1c41181f143f101d0c3d081b2a2b2609226e78077c277d057e25660362235e011e211a5b167912590e770a57,0x3836345614054c194e4d50410000006c731f6a4758135a4500110243040f067508010a03666968657d616e5d7425762178772037226d244f265128532a552c6f2e2d302f32317b497a5217397c3b3a3d3c293e0b40154209441d4607481b4a270c230e791054123f7e2b336b166718631a4b1c0d1e575c595e5b605f623564,0x37531b1517745a753b58020000007750544c354813443340113c31380f342f300d2c2d045700761952396c7b554a56466f424e3e6d3a51366b324f2e692a4d2667224b78657a496e636a47666162455e5f1e431a5d1641121f0e3f0a1d063d280b242b20097c297d077e276805642560035c231c011821145b10790c590870,0x3a383658161b504f52430000006e755d6c495a15004702130445061108770a030c290e6b6a677d63705f7627782320792239246f265128532a552c572e71302f323134337b4b7a54193b7c3d3c3f3e2b400d4217440b461f48094a1d4c074e251021125614417e2d356d18691a651c4d1e0f5c595e5b600162616437660568,0x39551d1719773d5a040000007952564e374a15463542133e333a113631320f2e2f2a0d02781b543b6e7b574c5848714450406f3c53386d3451306b2c4f2869244d20677a4b70656c496863644760615c451c5f1843145d10410c1f083f7600262d220b7c2b7d097e296a07662762055e251e031a23160112210e5b0a720659,0x3c3a387d1851544500000070775f5a4b001702490415064708130a790c050e2b102712696e657261782920252221243b267128532a552c572e5930733231343336357b4d7a561b3d7c3f3e41402d420f4419460d485d4a0b4c1f4e09501d5223145816437e2f376f1a6b1c671e4f5c115e5b600162036463663968076a6d6c,0x3b571f191b200600000021545850394c174837441540353c133833341130312c0f282f1d563d707b594e5a4a73465242713e553a6f3653326d2e512a6b264f2269004d72676e4b6a65664962635e471e611a45165f12430e5d0a417802793f240d7c2d7d0b7e2b6c096829640760275c051c251803142310010c74085b047a,0x3e3c3a001a47000000727961704d0219044b061708490a150c210e07102d1229142516677463202b22272423263d28732a552c572e59305b32753433363538377b4f7a581d3f7c414043422f4411461b480f4a5f4c0d4e5d500b521f5453565a18457e3139711c6d1e695c515e136001620364056665683b6a096c6f6e6b7d,0x3d595d1b5800000023565a523b4e194a39461742373e153a35361332332e112a31260f3f727b1d50004c754854447340573c713855346f30532c6d2851246b7a4f7469704d6c67684b646560495c631c4718611445105f0c432004214102087c2f7d0d7e2d6e0b6a2b660962295e071e271a05162512030e760a0106221f5b,0x403e3c02000000742163724f041b064d08190a4b0c170e231009122f142b162718001a65222d24292625283f2a752c572e59305b32013477363538373a397b511c5a1f417c43424544314613481d4a114c614e0f505f520d545d5655584976477e333b731e6f5c6b5e53601562036405660768676a3d6c0b6e71706d7d6920,0x1d207e0000003f3c003a3b383936373435323330312e2f2c2d2a2b28292627242522231e3d1c781a1b181916171415121310110e0f0c0d0a0b08090607040502037c015a5b585956575455525350514e4f4c4d4a4b484946474445424340417d211f3e76777475727370716e6f6c6d6a6b686966676465626360615e5f5c5d,0x5c7500000040593e573c553a533851364f344d324b30492e472c452a432841263f243d7e7d1e731c711a6f186d166b1469126710650e630c610a5f085d061f041d021b00195a17581556135411520f500d4e0b4c094a07480546034401425b223b20397837763574337231702f6e2d6c2b6a29682766256423622160795e77,0x7a0000003d3a1f381d361b3419321730152e132c112a0f280d260b24092207200578031a7e183b16391437123510330e310c2f0a2d082b06290427022500235a21587956775475527350714e6f4c6d4a6b486946674465426340613e5f3c5d7601745b725970576e556c536a51684f664d644b624960475e455c431e411c3f,0x5a1f021d001b7b195817561554135211500f4e0d4c0b4a094807460544034201203b783976377435723370316e2f6c2d6a2b682966276425622360215e795c771e751c731a71186f166d146b126910670e650c630a61085f065d047a405b3e593c573a5538533651344f324d304b2e492c472a4528432641243f223d,0x5a5b7c1e1b1c191a17181516131411120f100d0e0b0c090a07080506030401027b3c393a37383536333431322f302d2e2b2c292a2728252623242122792077787576737471726f706d6e6b6c696a67686566636461625f605d5e1f5c1d00597a57585556535451524f504d4e4b4c494a47484546434441423f403d3e3b] (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem tri_151 : ∃ τ : Fin 151 → Equiv.Perm (Fin 151), TriRot (fun i j => i ≠ j ∧ i.val + 1 ≠ j.val ∧ j.val + 1 ≠ i.val) τ :=
  CycSeven.pathRows 151 [0x258f4d478e6f6893498626826b7e8a7a69768d72676e8b22651e891a63168712610e850a5f0683925d90058c6d8823844580217c43781f7441701d243f201b1c3d1819143b10170c390815943795139635641160335c0f5831540d502f4c0b482d4409402b3c073829346c30272c044b916a81665b627f5e595a7d5657527b4e554a79465342773e513a75364f3273022a0371282e0000,0x706e242848570413060f080b0a070c6f0e6b108b128d148f169118271a6d1c1b1e1d201f22219385926a035568832a472c812e45307f3243347d364138053a313c153e11400d420944264679961923694a654c614e5d5087523f5429562b582d5a2f5c595e25603362676463665f955b6c904b719473727574777617783d7a497c3b7e53803982518437864f88358a4d8c898e7b000000,0x6f914f494b93278828846d808c7c6b788f7469708d2467208b1c651889146310870c610885925f6c838e268a25864782237e457a217643721f6e41221d1e3f1a1b163d12190e3b0a17943995159637661362355e115a33560f52314e0d4a2f460b422d3e093a2b360032292e064d90716a685d6481605b5c7f5859547d50574c7b4855447940533c7738513475042c05732a3000000007,0x72706e2a4a1508110a0d0c090e71106d128d148f169118271a291c011e1d201f22212423938792264d576a852c492e83304732813445367f38433a073c333e174013420f440b4628487b961b256b4c674e63505f52895441562b582d5a2f5c315e5b606f6235646966656861955d0059067394757477767978197a3f7c4b7e3d8055823b8453863988518a378c4f8e8b907d0000006c05,0x7127514b4d8a2a8601828e7e6d7a91766b728f6e69228d1e671a8b166512890e630a87926100856a5f8c6f8849842580477c23784574217043241f20411c1d183f141b103d0c19943b951796396815643760135c3558115433500f4c31480d442f400b3c2d3802342b30084f26736c93296683625d5e815a5b567f52594e7d4a57467b42553e793a533677062e07752c32000000099028,0x7472702c4c130c0f0e0b10731201148f169118271a291c2b1e03201f222124236e25938992284f7594872e4b308532493483364738813a453c093e35401942154411460d482a4a7d961d6f6d4e6950655261548b5643582d5a2f5c315e33605d62716437666b68676a63955f025b08170a777679787b7a1b7c417e4d803f8257843d8655883b8a538c398e51908d267f0000000007596c,0x7329534d4f8803849080017c27786d7491706b248f20691c8d1867148b10650c89926302876c6168858a4b866f82497e257a47762372456e2122431e1f1a41161d123f0e1b943d9519963b6a17663962155e375a13563552114e334a0f4631420d3e2f3a04362d320a51287500932b8c2c645f60835c5d5881545b507f4c59487d4457407b3c553879083009772e340000000b262a8e71,0x7674722e4e11100d12751403169118271a291c2b1e2d2005222124236e25706f938b922a51779479784d3287344b368538493a833c473e0b4037421b44174613480f4a2c4c7f961f7101506b52675463568d58455a2f5c315e336035625f64736639686d6a696c659561045d0a190c150e7b7a7d7c1d7e43804f82418459863f88578a3d8c558e3b9053268f288100000002095b008930,0x752b554f51862682037e297a017627726d6e91226b1e8f1a69168d12670e8b9265048900636a8766618871844b806f7c49782574477023244520211c43181f1441101d943f951b963d6c19683b641760395c155837541350354c114833440f40313c06382f340c532a7702932d8e2e8a0562855e5f5a83565d52814e5b4a7f4659427d3e573a7b0a320b7930360000000d282c90738c4d,0x78767430500f1477160518271a291c2b1e2d202f220724236e25706f7271938d922c5379947b7a7d7c89364d38873a4b3c853e49400d4239441d461948154a114c2e4e8196217303526d54695665588f5a475c315e336035623764616675683b6a016c6b00679563065f0c1b0e171013127f7e1f804582518443865b88418a598c3f8e57903d265528912a83000000040b5d028b324f34,0x772d5751538405802b7c03782974017027246d20911c6b188f1469108d9267068b02656c8968636487864d82717e4b7a6f764972256e4722231e451a211643121f9441951d963f001b6a3d6619623b5e175a39561552374e134a35461142333e083a31360e552c7904932f90308c07882860615c85585f5483505d4c81485b447f40593c7d0c340d7b32380000000f2a2e26758e4f8a73,0x7a787632527918071a291c2b1e2d202f223124096e25706f72717473938f922e557b947d7c7f7e81804f3a893c4d3e87404b420f443b461f481b4a174c134e305083962375055401566b58675a915c495e33603562376439666368776a3d6c03006d0269956508610e1d1019121514111621824784538645885d8a438c5b8e419059263f28572a272c85000000060d5f048d3451368b38,0x792f595355822d7e057a2b760372296e0122271e6d1a91166b128f9269088d0467008b6a65668962638473804d7c71784b746f7049242520471c23184514219443951f9641021d6c3f681b643d60195c3b5817543950154c3748134435400a3c333810572e7b06933126328e098a2a86075e875a615685525f4e834a5d4681425b3e7f0e360f7d343a000000112c30287790518c75884f,0x7c7a783454091c2b1e2d202f223124336e0b706f72717473767593919230577d947f7e8180838223848b3e4f4089424d4411463d48214a1d4c194e1550325285962577075603586d5a695c275e4b603562376439663b68656a796c3f00050201046b95670a63101f121b14171613187b1a49865588478a5f8c458e5d9043265b28412a592c292e87000000080f61068f3653388d3a513c,0x7b315b555780077c2d7805742b7003242920011c27186d1491926b0a8f0669028d6c67688b64656089824f7e737a4d7671724b6e6f22491e251a471623944595219643041f00416a1d663f621b5e3d5a19563b52174e394a154637420c3e353a1259307d0893332834900b8c2c8809842f5c635887546150854c5f4883445d40811038117f363c000000132e322a7926538e778a518675,0x7e7c7a36562d202f223124336e35700d727174737675787793279232597f9481808382858425864b8851428b444f4613483f4a234c1f4e1b501752345487966f790958055a015c6b5e29604d62376439663b683d6a676c7b004102070403066d95690c651221141d161918151a7d1c0b1e578a498c618e47905f2645285d2a432c5b2e2b30890000000a1163089138553a8f3c533e8d40,0x7d335d57597e2f7a07762d72056e2b22031e291a011627926d0c91086b048f00696a8d6667628b5e6580757c4f7873744d7071244b206f1c491825944795239645062102436c1f6841641d603f5c1b583d5419503b4c174839440e40373c145b327f0a93352a36260d8e2e8a0b863182095a89566352874e614a85465f4283123a1381383e0000001530342c7b285590798c5388778451,0x807e7c38583124336e357037720f7473767578777a79932992345b81948382858487866f884d8a598c8d465148154a414c254e21501d52195436568996717b0b5a075c035e6d602b624f6439663b683d6a3f6c69007d0243040906050801956b0e671423161f181b1a171c7f1e0d202f224b8e639049266128472a5f2c452e5d302d328b0000000c13650a273a573c913e55408f425344,0x7f355f595b7c09782f7407702d2405202b1c03182992010e270a6d0691026b6c8f6869648d60675c8b7e517a75764f72736e4d22711e4b1a6f9449952596470823044500216a43661f62415e1d5a3f561b523d4e194a3b461042393e165d34810c93372c38280f90308c0d8833840b80315865548950634c8748614485143c15833a400000001732362e7d2a57267b8e558a7986538277,0x82807e3a5a35703772397411767578777a797c7b932b92365d8394858487868988718a4f8c5b8e4d90534a174c434e6f5023521f541b5638588b96737d0d5c095e056001622d6451663b683d6a3f6c41006b027f0445060b08070a03956d1069162518211a1d1c191e81200f223124336e65264b28632a492c612e47305f322f348d0000000e15670c293c593e27405742914455468f48,0x8137615b5d7a317609722f6e07222d1e051a2b920310290c010827046d00916a6b668f62695e8d5a677c7778517475704f2473204d1c71944b956f96490a25064702236c4568216443601f5c41581d543f501b4c3d4812443b40185f36830e93392e3a2a1126328e0f8a35860d82337e0b568b52654e894a634687163e17853c42000000193438307f2c59287d90578c7b885584798053,0x8482803c5c39743b761378777a797c7b7e7d932d92385f8594878689888b8a738c518e5d904f266728194e45507152255421561d583a5a8d96757f0f5e0b60076203642f6653683d6a3f6c410043026d04810647080d0a090c059501126b186f1a231c1f1e1b2083221124336e357037724d2a652c4b2e63304932613431368f0000001017690e2b3e5b402942594427465748914a554c,0x8339635d5f780b74317009242f20071c2d9205122b0e030a29060102276c6d6891646b608f5c69588d7a53767772516e75224f1e73944d9571964b0c6f0849042500476a23664562215e435a1f5641521d4e3f4a14463d421a61388510933b303c2c13283490118c37880f8435800d7c335467508b4c654889184019873e440000001b363a32812e5b2a7f26598e7d8a57867b82557e79,0x8684823e5e3d78157a797c7b7e7d807f932f923a61879489888b8a8d8c758e53905f265128692a4f2c475273546f5623581f5a3c5c8f96778111600d62096405663168556a3f6c41004302450401068308490a0f0c0b0e079503146d1a711c251e21201d228524136e3570377239743b76672e4d3065324b34633633389100000012196b102d405d422b445b462948594a274c574e1b50,0x853b655f617633720b6e3122091e2f9207142d10050c2b0803042900016a27666d62915e6b5a8f566978797453707724512075944f9573964d0e710a4b066f02496c256847642360455c215843541f50414c16483f441c633a8712933d323e2e152a3626138e398a118637820f7e357a0d528d4e674a8b1a421b8940460000001d383c3483305d2c81285b907f8c59887d8457807b7c55,0x8886844060177c7b7e7d807f82819331923c6389948b8a8d8c8f8e779055266128532a6b2c512e693075567158255a215c3e5e9196798313620f640b660768336a576c41004302450447060308850a4b0c110e0d1009950516011c731e6f2023221f24876e1570377239743b763d783f7a4f3267344d366538353a27000000141b6d122f425f442d465d482b4a5b4c294e59501d524954,0x873d676163740d7033240b20319209162f12070e2d0a05062b02036c2968016427606d5c91586b548f765572796e53227794519575964f10730c4d0871044b006f6a49662562475e235a45562152434e184a41461e653c8914933f344030172c382815903b8c138839841180377c0f783550694c8d1c441d8b42480000001f3a3e3685325f2e832a5d26818e5b8a7f8659827d7e577a7b,0x8a888642627d807f828184839333923e658b948d8c8f8e919079265728632a552c6d2e53306b325134735a6f5c235e406027967b85156411660d68096a356c59004302450447064908050a870c4d0e13100f120b950718031e752071222524216e8970177239743b763d783f7a417c197e69364f38673a373c29000000161d0114314461462f485f4a2d4c5d4e2b505b521f544b567758,0x893f69636572356e0d2233920b18311409102f0c07082d0405002b6a03662962015e275a6d5691526b747b7055247994539577965112750e4f0a73064d02716c4b686f644960255c4758235445501a4c434820673e8b169341364232192e3a2a17263d8e158a3b861382397e117a37760f4e8f1e461f8d444a000000213c403887346130852c5f2883905d8c81885b847f80597c7d7857,0x8c8a884464818483868593359240678d948f8e919027267b28592a652c572e013055326d3453366b38715e2560426229967d87176613680f6a0b6c37005b024504470649084b0a070c890e4f10151211140d95091a0520772273246f6e23708b7219743b763d783f7a417c437e1b807f82513a693c393e2b000000181f031633466348314a614c2f4e5f502d525d5421564d58795a755c,0x8b416b6567700f2435920d1a33160b12310e090a2f0607022d6c05682b640360295c015827546d509172576e7b945595799653147710510c75084f0473004d6a71664b626f5e495a255647521c4e454a2269408d1893433844341b303c2c19283f90178c3d8815843b80137c39781174372048218f464c000000233e423a89366332872e612a85265f8e838a5d8681825b7e7f7a59767d,0x8e8c8a466685888793379242698f949190272629287d2a5b2c672e593003325734013655386d3a533c6f6244642b967f891968156a116c0d0039025d04470649084b0a4d0c090e8b105112171413160f950b1c07227924756e717025728d741b763d783f7a417c437e45801d82818483866b3e3b402d0000001a2105183548654a334c634e315061522f545f5623584f5a7b5c775e7360,0x8d436d67696e37920f1c35180d1433100b0c860809042f00076a2d6605622b5e035a2956015227224a707d9457957b9655167912530e770a510675024f6c73684d6471604b5c6f5849541e50474c246b428f1a93453a46361d323e2e1b2a4126198e3f8a17233d82157e3b7a13763972113191484e0000002540443c8b3865348930632c87286190858c5f8883845d80817c5b787f7459,0x908e8c486889933992446b9194272629282b2a7f2c5d2e69305b32053459360338573a013c553e6d4046662d96818b1b6a176c13000f023b045f0649084b0a4d0c4f0e0b108d1253141916151811950d1e09247b6e777073726f748f761d783f7a417c437e458047821f8483868588878a3d422f0000001c23071a374a674c354e65503352635431566158255a515c7d5e796075627164,0x8f4501696b4a111e371a0f1635120d0e330a0b063102096c2f6807642d60055c2b58035429244c25279459957d9657187b145510790c530877045100756a4f6673624d5e715a4b562052494e926d44911c93473c48381f3440301d2c43281b90418c19883f8417803d7c15783b741370396e500000006f42463e8d3a67368b32652e892a6326878e618a85865f82837e5d7a81765b727f,0x26908e4a963b6a466d279429282b2a2d2c812e5f306b325d3407365b38053a593c033e574001423f442f25838d1d6c1900150211043d0661084b0a4d0c4f0e51100d128f1455161b18171a13950f200b6e7d7079727574717691781f7a417c437e45804782498421868588878a898c8b93920000001e31091c394c694e37506752355465563358635a6f5c535e7f607b62776473664868,0x9147036b6d20391c111837140f10350c0d0833040b00316a09662f62075e2d5a05562b6e4e6f294c52957f96591a7d1657127b0e550a79065302776c516875644f60735c4d5822544b50700146271e93493e4a3a213642321f2e452a1d26438e1b8a418619823f7e177a3d7615723b9213000000714448408f3c69388d3467308b2c65288990638c8788618485805f7c83785d7481945b,0x2892904c23480129942b2a2d2c2f2e833061326d345f3609385d3a073c5b3e05405942034441463322858f1f001b02170413063f08630a4d0c4f0e511053120f14911657181d1a191c1595116e0d707f727b7477767378277a217c437e4580478249844b862088878a898c8b8e8d933d0000006c6f0b1e3b4e6b503952695437566758355a655c715e556081627d64796675684a6a3196,0x4b6d712395002b6a91664962215e475a1f5645521d4e434a1b464142193e3f3a17363d32152e3b941393016402608f5c68588d546b508b4c694889446740873c653885346330832c6192818e5f8a7f865d827d7e5b7a7b765972796e5722771e551a75165312730e512806294f040a0000003996118837840f80357c0d7833740b70312409202f1c07182d140510900c03082a6f6c4d8c,0x4e4c4a04248e29798c610623085f0a210c5d0e1f105b121d142b160d183b1a371c331e2f2002225796392c352e31302d324d348f3669386b3a6d3c013e0340914241444346454847936392006f4f945150535255543d561958255a175c775e15607562136473661168716a676c590000003f498d6e89708572817465761b78057a077c097e0b807d824b840f868b88878a83957f907b2a,0x4d0173256f6c02684b642360495c215847541f50454c1d4843441b40413c19383f3417303d9415953b660462915e6a5a8f566d528d4e6b4a8b466942893e673a87366532852e63928390618c81885f847f805d7c7d785b747b7059247920571c771855147510532a082b51060c0000002d96138a39861182377e0f7a35760d72336e0b22311e091a2f160712260e050a2c71004f8e9303,0x504e4c066e7b8e6308250a610c230e5f1021125d141f162d180f1a3d1c391e3520312204245996414b373033322f344f3691386b3a6d3c013e03400542274443464548474a49936592027151945352555457563f581b5a6f5c195e79601762776415667568136a736c69005b000000902b8f708b728774837667781d7a077c097e0b800d827f844d8611888d8a898c859581267d2c3b2e,0x4f03756f716a4d6625624b5e235a49562152474e1f4a45461d42433e1b3a413619323f9417953d96156427606c5c915801548f506d4c8d486b448b40693c89386734873065928526638e838a618681825f7e7f7a5d767d725b6e7b22591e791a57167712552c0a2d53080e0000002f00048c3b8813843980117c37780f7435700d2433200b1c311809142810070c2e7302519093056806,0x52504e0870650a6f0c630e2510611223145f1621182f1a111c3f1e3b2037223324066e5b96434d9172353431365138273a6d3c013e03400542074429464548474a494c4b93679204735394555457565958415a1d5c715e1b607b62196479661768776a156c75006b025d000000262d7d908d7489768578697a1f7c097e0b800d820f8481864f88138a8f8c8b8e879583287f2e3d303932,0x5105777173686f644d60255c4b5823544950214c47481f4445401d3c43381b34419419953f96178e3d62005e275a03569152014e8f4a6d468d426b3e8b3a69368932679287286590858c638883846180817c5f787f745d707d245b207b1c59187914572e0c2f550a100000003102066c4f8a15863b82137e397a117637720f6e35220d1e331a0b162a12090e307504532693076a086629,0x5452500a72710e65106f12631425166118231a311c131e41203d223924356e08705d96454f27748f763338533a293c013e03400542074409462b48474a494c4b4e4d93699206755594575659585b5a435c1f5e73601d627d641b667b68196a796c170077026d045f000000282f7f26670c8b78877a6b7c217e0b800d820f8411868388518a158c918e8d908995852a81303f323b343736,0x5307797375664f626f5e4d5a25564b52234e494a214647421f3e453a1d3643941b95419619903f8c1760295c055827540350914c01488f446d408d3c6b388b346992892a6726878e658a85866382837e617a81765f727f6e5d227d1e5b1a7b1659300e31570c1200000033040800516a71883d8415803b7c13783974117037240f20351c0d182c140b10327706552893096c0a682b6402,0x5654520c746712711465166f18631a251c331e152043223f243b6e37700a725f964751297691788d7a553c2b3e03400542074409460b482d4a494c4b4e4d504f936b920877579459585b5a5d5c455e216075621f647f661d687d6a1b6c7b00190279040106610000002a318128690e7310897c6d7e23800d820f8411861388858a538c178e27908f268b95872c833241343d363938353a,0x55097b75776471604f5c6f584d5425504b4c234849442140473c1f3845941d9543961b26418e198a3f5e075a29560552274e034a914601428f3e6d3a8d366b928b2c69288990678c878865848580637c8378617481705f247f205d1c7d185b321033590e1400000035060a02536c7368518617823d7e157a3b761372396e1122371e0f1a2e160d12347908572a930b000c6a2d6604622b,0x5856540e7673166718711a651c6f1e358417224524416e3d7039720c74619649532b78277a8f7c8b7e2d400542074409460b480d4a2f4c4b4e4d504f5251936d920a7959945b5a5d5c5f5e476023627764216681681f6a7f6c1d007d021b047b060308630000002c33832a6b1075126914018020820f2511861388158a878c558e1990292691288d95892e853443363f383b3a373c573e,0x570b7d777962515e715a4f566f524d4e254a4b462342493e213a47941f9545961d2843901b8c4188195c2b5807542950054c274803449140013c8f386d928d2e6b2a8b26698e898a67868782657e857a63768372616e81225f1e7f1a5d3412355b101600000037080c045500756a536673843f80177c3d7815743b7013243920111c30180f14367b0a592c930d020e6c2f6806642d6009,0x5a58561078691a731c671e712037221924476e43703f723b740e7663964b552d7a297c917e8d800382074409460b480d4a0f4c314e4d504f525154539301920c7b5b945d5c5f5e61604962256479662368836a216c81001f027f041d067d08050a650000002e35852c6d1277146b1675186f8411861388158a178c898e57901b262b28272a8f958b3087364538413a3d3c393e59402f42,0x590d7f797b60735c515871544f506f4c4d4825444b40233c4994219547961f2a45261d8e438a1b86415a09562b52074e294a05462742033e913a01928f306d2c8d286b908b8c698889846780877c65788574637083246120811c5f3614375d1218000000390a0e065702776c556875645382197e3f7a17763d72156e3b22131e321a1116387d0c5b2e930f041000316a08662f620b5e2d,0x5c5a58127a751e6920732239241b6e4970457241743d76107865964d572f7c2b7e27808f82058471860b480d4a0f4c114e33504f5251545356559303920e7d5d945f5e616063624b646f667b68256a856c23008302210481061f087f0a070c670000003037872e011479166d18771a6b1c1388158a178c198e8b9059261d282d2a292c91958d328938473a433c3f3e3b405b4231440946,0x5b0f817b7d5e535a73565152714e4f4a6f464d42253e4b9423954996212c47281f90458c1d8843841b582d5409502b4c074829440540273c03929132012e8f2a6d268d8e6b8a8b866982897e677a87766572856e6322831e613816395f141a0000003b0c100859047900576a776655627580417c19783f7417703d241520341c13183a7f0e5d309311061202336c0a6831640d602f5c0b,0x5e5c5a147c6b2275243b6e1d704b72477443763f78127a67964f59317e2d802982918407867388158a0f4c114e1350355251545356555857930592107f5f946160636265644d6671687d6a6f6c87002502850423068308210a810c090e690000003239893003167b18011a791c6d1e7720178c198e1b908d265b281f2a2f2c2b2e27958f348b3a493c453e41403d425d4433460b480d4a,0x5d11837d7f5c755853547350514c71484f446f404d9425954b96232e492a2126478e1f8a45861d8243560b522d4e094a2b460742293e059227340330912c01288f906d8c8d886b848b80697c89786774877065248520633a183b61161c0000003d0e120a5b067b02596c796857647760557e1b7a417619723f6e1722361e151a3c81105f32931308140435000c6a33660f62315e0d5a2f,0x605e5c167e776e3d701f724d7449764578417a147c6996515b33802f822b8427860988758a178c198e13501552375453565558575a59930792128161946362656467664f68736a7f6c710089026f0487062508850a230c830e0b106b000000343b8b3205187d1a031c7b1e012079226d241b901d268f285d2a212c312e2d30299591368d3c4b3e474043423f445f4635480d4a0f4c114e,0x5f13857f815a55567552534e734a514671424f946f954d9625304b2c23284990218c47881f8445801d542f500b4c2d4809442b40079229360532272e032a9126018e8f8a6d868d826b7e8b7a69768972676e8722653c1a3d63181e0000003f10140c5d087d045b007b6a59667962575e777c43781b74417019243820171c3e8312613493150a160637020e6c3568116433600f5c31580d,0x62605e18803f7221744f764b78477a437c167e6b96535d358231842d8629880b8a778c198e1b901d26175439565558575a595c5b93099214836394656467666968516a756c810073028b04710689086f0a870c250e85100d126d000000363d8d34071a7f1c051e7d2003227b24016e79701f28912a5f2c232e33302f322b9527388f3e4d404942454441466148374a0f4c114e13501552,0x61158781835877545550754c53487344519471954f966f324d2e252a4b26238e498a218647821f7e45520d4e2f4a0b462d4209922b3807342930052c27280390918c01888f846d808d7c6b788b7469708924673e1c3f651a200000004112160e5f0a7f065d027d6c5b687b645960795c577a1d7643721b6e3a22191e408514633693170c180839041000376a13663562115e335a0f5631,0x6462601a82237651784d7a497c457e18806d96555f378433862f882b8a0d8c798e1b901d261f28212a3b58575a595c5b5e5d930b9216856594676669686b6a536c7700830275048d0673088b0a710c890e6f1087120f1401000000383f8f36091c811e07207f2205247d6e03707b724174272c612e2530353231342d95293a91404f424b4447464348634a394c114e1350155217541956,0x6317898385565752774e554a754653947395519671344f306f2c4d2825904b8c238849842180477c1f50314c0d482f440b922d3a09362b32072e292a0526278e038a918601828f7e6d7a8d766b728b6e69401e41671c2200000043141810610c81085f047f005d6a7d665b627b5e595a797845741d703c241b20428716653893190e1a0a3b061202396c156837641360355c115833540f,0x6664621c84537a4f7c4b7e47801a820196576139863588318a2d8c0f8e7b901d261f28212a232c292e595c5b5e5d605f930d921887679469686b6a6d6c55007902850477068f08750a8d0c730e8b10711289141116030000003a4191380b1e832009228124076e7f7005727d744376257863306f32373433362f952b3c274251444d464948454a654c3b4e13501552175419561b583d5a,0x65198b8587547950574c774855947595539673365132712e4f2a6f264d8e258a4b862382497e217a474e0f4a31460d922f3c0b382d3409302b2c07282990058c278803849180017c8f786d748d706b422043691e2400000045161a12630e830a610681025f6c7f685d647d605b5c7b5859761f723e6e1d22448918673a931b101c0c3d0814043b00176a39661562375e135a3556115233,0x6866641e86517e4d8049821c84039659633b88378a338c2f8e11907d261f28212a232c252e2b3065325d605f6261930f921a8969946b6a6d6c010057027b0487067908910a770c8f0e75108d1273148b161318050000003c43273a0d2085220b24836e0970817207747f7645786f7a557c71343936353831952d3e294453464f484b4a474c674e3d501552175419561b581d5a3f5c5b5e,0x671b8d878952594e794a579477955596753853347330512c71284f906f8c4d8825844b80237c4978214c33480f92313e0d3a2f360b322d2e092a2b26078e298a05862782037e917a01768f726d4422456b206e00000047181c146510850c630883046100816a5f667f625d5e7d5a5b567b7440701f24468b1a693c931d121e0e3f0a16063d02196c3b6817643960155c37581354355011,0x6a686620884f824b841e8605965b653d8a398c358e319013267f28212a232c252e6f302d32673473366164639311921c8b6b946d6c0100030259047d0689087b0a270c790e911077128f1475168d18151a070000003e45293c0f2287240d6e85700b72837409768178477a717c577e53803b38373a33952f402b465548514a4d4c494e69503f52175419561b581d5a1f5c415e5d605f62,0x691d8f898b507b4c599479955796773a55367532532e732a5126718e4f8a6f864d82257e4b7a2376424a119233400f3c31380d342f300b2c2d2809902b8c078829840580277c03789174014624476d2270000000491a1e166712870e650a85066302836c616881645f607f5c5d587d545b72216e488d1c6b3e931f142010410c18083f041b003d6a19663b62175e395a15563752134e35,0x6c6a68228a4d86208807965d673f8c3b8e379033261528812a232c252e6f3071322f34693675383d3a659313921e8d6d940100030205045b067f088b0a7d0c290e7b1027127914911677188f1a171c0900000040472b3e1124896e0f7087720d7485760b78837a497c737e598055825184393c359531422d48574a534c4f4e4b506b52415419561b581d5a1f5c215e43605f6261646366,0x6b1f918b8d4e5b947b955996793c573877345530752c53287390518c71884f846f804d7c2578447423923542113e333a0f3631320d2e2f2a0b262d8e098a2b860782297e057a277603486e490124720000004b1c201869148910670c870865048500636a83666162815e5f5a7f565d527d704a8f1e6d409321162212430e1a0a41061d023f6c1b683d6419603b5c175839541550374c13,0x6c6a248c228a09965f69418e3d9039263528172a832c252e6f307132733431366b38773a3f3c3b3e1592208f01940302050407065d08810a8d0c7f0e2b107d1229147b162718791a911c191e0b00000042492d40136e8b70117289740f7687780d7a857c4b7e75805b82578453864f88379533442f4a594c554e51504d526d5443561b581d5a1f5c215e236045626164636665686793,0x6d21278d8f947d955b967b3e593a79365732772e552a7526538e738a518671824f7e6f7a467625724c441340353c113833340f30312c0d282f900b8c2d8809842b80077c2978054a704b036e740000004d1e221a6b168b12690e890a67068702656c856863648360615c81585f547f505d91200142932318241445101c0c43081f0441001d6a3f661b623d5e195a3b561752394e159237,0x200926e6c0b96616b43903f263b28372a192c852e6f3071327334753633386d3a793c413e3d403995229103940504070609085f0a830c8f0e81102d127f142b167d18291a7b1c271e1b200d000000444b2f4215708d7213748b761178897a0f7c877e4d8077825d8459865588518a248c3546314c5b4e575053524f54015645581d5a1f5c215e23602562476463666568676a6993178e,0x123298f22955d967d405b3c7b3859347930572c77285590758c538873845180717c48786f744e272542373e133a35361132332e0f2a31260d8e2f8a0b862d82097e2b7a074c724d0570760000004f20241c6d188d146b108b0c690889046700876a65668562635e835a615681525f947f034493911a6e1647121e0e450a210643021f6c41681d643f601b5c3d5819543b501792394615,0x402007090636d452641283d2a392c1b2e87307132733475367738353a013c7b3e43403f423b9537480594070609080b0a610c850e911083122f1481162d187f1a2b1c7d1e29201d220f000000464d314417728f7415768d78137a8b7c117e89804f8279845f865b88578a538c6e8e0d96334e5d505952555451560358475a1f5c215e236025626f6449666568676a696c6b9319922427,0x3252b9127967f425d3e7d3a5b367b32592e792a5726778e558a75865382737e4a7a7176502924054640153c373813343530112c33280f90318c0d882f840b802d7c094e744f07727800000051226e1e011a8f166d128d0e6b0a8b066902896c676887646560855c63588354619481955f936f1c701849142010470c230845042100436a1f6641621d5e3f5a1b563d5219923b48174439,0x6040272264728432a3f2c3b2e1d308932733475367738793a373c033e7d40454241443d95394a355009080b0a0d0c630e871027128514311683182f1a811c2d1e7f202b221f2411000000484f33461974917617788f7a157c8d7e13808b8251847b8661885d8a598c558e70900f9665015f525b5457565358055a495c215e236025626f6471664b68676a696c6b006d931b926e290794,0x56f2d2729445f407f3c5d387d345b307b2c59287990578c7788558475804c7c7378522b6e074893713e393a15363732132e352a1126338e0f8a31860d822f7e0b50765109747a00000053247020031c911801148f106d0c8d086b048b00696a89666762875e655a8556639483956196811e721a4b162212490e250a47062302456c216843641f60415c1d583f541b923d4a19463b4217,0x806047428452c412e3d301f328b3475367738793a7b3c393e05407f42474443463f953b4c375261540d0c0f0e65108912291487163318851a311c831e2f2081222d24216e130000004a5135481b762778197a917c177e8f8015828d8453867d88638a5f8c5b8e5790722611966703492a5d565958555a075c4b5e236025626f64716673684d6a696c6b006d0201931d92702b09940b0a,0x7712f292b42813e5f3a7f365d327d2e5b2a7b26598e798a578677824e7e757a542d70094a937320743c173839341530372c13283590118c33880f8431800d5278530b767c000000556e7222051e271a03169112010e8f0a6d068d026b6c8b6869648960675c87586594859563968346611c4d1824144b106f0c490825044700236a45662162435e1f5a41561d923f4c1b483d4419403b,0xa0806762a43303f3221348d367738793a7b3c7d3e3b40074281444946454841953d4e395463565f58111067128b142b168918351a871c331e8520312283242f6e2370150000004c53374a1d78297a1b7c277e1980918217848f8655887f8a658c618e5d9059267428139669054b2c472e5b5a575c095e4d6025626f6471667368756a4f6c6b006d02010403931f92722d0b940d0c0f0e,0x973312b2d40613c81385f347f305d2c7d285b907b8c598879845080777c562f720b4c937522761e4f3a3b361732392e152a3726138e358a118633820f547a550d787e000000577074240720291c051827140310910c01088f046d008d6a6b668b62695e895a67948795659685486344831a6e164d12710e4b0a6f064902256c476823644560215c43581f92414e1d4a3f461b423d3e19,0xc0a08782c413423368f38793a7b3c7d3e7f403d42094483464b48474a43953f503b566558615a5d5c69148d162d188b1a371c891e352087223324856e31702572170000004e55394c1f7a2b7c1d7e29801b82278419869188578a818c678e63905f265b28762a15966b074d2e49304532595e0b604f626f6471667368756a776c51006d020104030605932192742f0d940f0e11101312,0xb75332d2f3e833a613681325f2e7f2a5d267d8e5b8a7b865282797e5831740d4e9377247820511c703819343b30172c39281590378c1388358411567c570f7a800000005972766e09222b1e071a29160512270e030a910601028f6c6d688d646b608b5c699489956796874a6546854263184f1473104d0c71084b046f00496a25664762235e455a219243501f4c41481d443f401b3c3d,0xe0c0a7a2e2538913a7b3c7d3e7f4081423f440b4685484d4a494c459541523d58675a635c5f5e5b608f182f1a8d1c391e8b2037228924356e877033726f741900000050573b4e217c2d7e1f802b821d8429861b88278a598c838e6990652661285d2a782c17966d094f304b32473443360d62516471667368756a776c790053020104030605080793239276310f941110131215146b16,0xd77352f313c633883346130812c5f287f905d8c7d8854847b805a33760f5093796e7a22531e721a51363d32192e3b2a1726398e158a378613587e59117c820000005b7478700b242d20091c2b1807142910050c270803049100016a8f666d628d5e6b948b956996894c674887446540851675124f0e730a4d0671024b6c6f6849642560475c23924552214e434a1f4641421d3e3f3a1b,0x100e0c7c30273c7d3e7f408142834441460d48874a4f4c4b4e479543543f5a695c655e61605d620f64311c8f1e3b208d2239248b6e37708972357471761b00000052593d50237e2f8021822d841f862b881d8a298c5b8e85906b266728632a5f2c7a2e1996010b51324d34493645386f3a53667368756a776c79007b02550403060508070a09932592783311941312151417166d18911a,0xf793731333a85366332832e612a81265f8e7f8a56867d825c35781152937b707c245520741c531877341b303d2c19283b90178c3988155a805b137e840000005d767a720d6e2f220b1e2d1a09162b12070e290a05062702036c916801648f606d948d956b968b4e694a89466742873e65145110750c4f0873044d00716a4b666f62495e259247542350454c214843441f40413c1d383f,0x12100e7e327f4081428344854643480f4a894c514e4d5049954556415c6b5e676063625f641166556891203d228f243b6e8d7039728b74377673781d000000545b3f522580318223842f8621882d8a1f8c2b8e5d9087266d28692a652c612e7c301b96030d53344f364b38473a713c293e756a776c79007b027d0457060508070a090c0b936f927a351394151417161918011a271c331e,0x117b3933353865348530632c83286190818c58887f845e377a1354937d727e6e5722761e551a791653323f2e1b2a3d26198e3b8a175c825d1580860000005f787c740f7031240d202f1c0b182d1409102b0c070829040500276a0366916201948f956d968d506b4c8b4869448940673c8712770e510a75064f02736c4d6871644b606f9249562552474e234a45462142433e1f3a41361d,0x1412108034834485468748454a114c8b4e53504f524b954758435e6d606962656461661368576a776c3f24916e3d708f723b748d763978757a1f000000565d41546f82338425863188238a2f8c218e2d905f268928012a6b2c672e63307e321d96050f553651384d3a493c733e2b40814279007b027d047f065908070a090c0b0e0d9371927c371594171619181b1a031c291e35202722,0x137d3b3537368732652e852a6326838e5a8a818660397c1556937f74807059247820571c7b18551479301d2c3f281b903d8c195e845f178288000000617a7e761172336e0f22311e0d1a2f160b122d0e090a2b060702296c056827640394919501968f526d4e8d4a6b468b42693e893a6710530c7708510475004f6a73664d6271924b586f544950254c474823444540213c43381f3441,0x16141282368748894a474c134e8d50555251544d95495a456001626b6467666368156a596c79007b0227703f7291743d768f783b7a777c21000000585f4356718435866f88338a258c318e23902f2661288b2a032c6d2e6930653280341f9607115738533a4f3c4b3e75402d42834485467d047f0681085b0a090c0b0e0d100f9373927e39179419181b1a1d1c051e2b2037222924416e,0x157f3d3739346730872c652885905c8c8388623b7e175893817682725b6e7a22591e7d1a57167b12552e412a1d263f8e1b60866119848a000000637c807813743570112433200f1c31180d142f100b0c2d0809042b00076a2966059427950396915401508f4c6d488d446b408b3c6938890e790a53067702516c75684f6473924d5a71564b526f4e494a25464742233e453a213643321f,0x18161484388b4c494e15508f52575453564f954b5c476203646d666968656a176c5b007b027d047f06417427763f78917a3d7c797e230000005a61455873863788718a358c6f8e339025263128632a8d2c052e01306b326734823621960913593a553c513e4d4077422f4485468748894a8108830a5d0c0b0e0d100f1211937592803b19941b1a1d1c1f1e07202d2239242b6e43702972,0x17813f393b32892e672a87265e8e858a643d80195a93837884745d707c245b207f1c59187d1457107b2c1f2841901d6288631b868c000000657e827a15763772136e3522111e331a0f1631120d0e2f0a0b062d02096c2b6807942995059627560352914e014a8f466d428d3e6b3a8b36690c550879045300776a516675924f5c73584d5471504b4c6f4849442540473c23384534213043,0x1a1816863a4b50175291545956555851954d5e4964056601686b6a676c19005d027d047f068108830a2978417a277c3f7e7b80250000005c63475a7588398a738c378e719035266f28332a652c8f2e073003326d346936843823960b155b3c573e53404f42794431468748894a8b4c8d4e850c5f0e0d100f12111413937792823d1b941d1c1f1e212009222f243b6e2d7045722b744376,0x1983413b3d30692c89286090878c663f821b5c93857a86765f727e6e5d22811e5b1a7f1659127d0e572a43261f648a651d888e0000006780847c17783974157037241320351c111833140f10310c0d082f040b002d6a09942b950796295805542750034c914801448f406d3c8d386b348b0a7b065502796c53687792515e755a4f5673524d4e714a4b466f42493e253a47362332452e21,0x1c1a18883c195427565b58575a53954f604b660768036a6d6c69001b025f047f068108830a850c870e437c297e41807d826f0000005e65495c778a3b8c758e399073263728712a352c672e91300932053401366b38863a25960d175d3e5940554251447b463348894a8b4c8d4e8f504d5261100f121114131615937992843f1d941f1e212023220b24316e3d702f7247742d7645782b7a,0x1b85433d3f2e8b2a6226898e6841841d5e93877c8878617480705f2483205d1c81185b147f10590c7d2821668c671f8a900000006982867e197a3b761772396e1522371e131a35161112330e0f0a31060d022f6c0b942d9509962b5a07562952054e274a03469142013e8f3a6d368d326b0857047b00556a79925360775c515875544f50734c4d4871444b406f3c493825344730232c45,0x1e1c1a8a3e29585d5a595c559551624d68096a056c01006b021d0461068108830a850c870e891063122b8043827f847100000060674b5e798c3d8e77903b267528392a732c372e693027320b34073603386d3a883c6f960f195f405b42574453467d48354a8b4c8d4e8f5091524f541b5611141316151817937b9286411f942120232225240d6e33703f72317449762f78477a2d7c457e,0x1d87453f412c64288b906a43861f6093897e8a7a63768272616e85225f1e831a5d1681125b0e7f0a59688e69218c260000006b8488801b7c3d7819743b7017243920151c371813143510110c33080f0431000d942f950b962d5c09582b540750294c054827440340913c01388f346d308d067d02576c7b925562795e535a77565152754e4f4a73464d42713e4b3a6f364932252e472a23,0x201e1c8c405f5c5b5e579553644f6a0b6c070003026d041f066308830a850c870e89108b1265141316458481867300000062694d607b8e3f9079263d28772a3b2c752e39306b3229340d360938053a013c8a3e7196111b61425d44594655487f4a374c8d4e8f509152275451561d582b5a1518171a19937d9288432194232225246f6e0f703572417433764b78317a497c2f7e47802d82,0x1f894741432a8d266c45882162938b808c7c65788474637087246120851c5f1883145d10810c5b087f6b238e280000006d868a821d7e3f7a1b763d72196e3b22171e391a15163712130e350a110633020f9431950d962f5e0b5a2d5609522b4e074a29460542273e033a913601328f2e660459007d9257647b60555c795853547750514c75484f4473404d3c71384b346f30492c256a90,0x22201e8e425d6059955566516c0d000902050401062108650a850c870e89108b128d1467161518171a838875000000646b4f627d9041267b283f2a792c3d2e77303b326d342b360f380b3a073c033e8c407396131d63445f465b48574a814c394e8f5091522754295653581f5a2d5c615e191c1b937f928a45239425246f6e717011723774437635784d7a337c4b7e318049822f844786,0x21934943452892478a2364868d828e7e677a8b766572896e6322871e611a85165f12830e5d0a81065b002a00000001888c841f80417c1d783f741b703d2419203b1c171839141510370c13083504119433950f9631600d5c2f580b542d50094c2b4807442940053c273803349130682c8f027f9059667d62575e7b5a55567952534e774a514675424f3e733a4d3671324b2e6f6c266d25,0x24222090445b95576853000f020b0407060308230a670c870e89108b128d148f166918171a191c1b1e77000000666d51647f2643287d2a412c7b2e3f3079323d3401362d38113a0d3c093e05408e427596151f654661485d4a594c834e3b509152275429562b58555a215c2f5e63605f621d9381928c4725946f6e71707372137439764578377a4f7c357e4d8033824b8431864988858a,0x948d4b4547498c2566938f849080697c887867748b7065248920631c8718611485105f0c83085d0481000000038a8e862182437e1f7a41761d723f6e1b223d1e191a3b161712390e150a370613923595119633620f5e315a0d562f520b4e2d4a09462b42073e293a053627326a2e912a02235b687f6459607d5c57587b545550794c534877445140753c4f3873344d30710028016f262c,0x93242226465900550211040d060908050a250c690e89108b128d148f1691186b1a191c1b1e1d201f000000680153668128452a7f2c432e7d3041327b343f3603382f3a133c0f3e0b4007429044779617216748634a5f4c5b4e85503d52275429562b582d5a575c235e3160656261645d9583928e496f9471707372757415763b78477a397c517e37804f8235844d8633884b8a878c796a,0x27490596011e131a39161112370e0f0a35060d02336c0b68316409602f5c07582d7050712b4e540000005b1c7f1859147d10570c7b0855047900536a77665162755e4f5a24564d527203482920934b404c3c233844342130472c1f2845901d8c43881b844180197c3f7817743d9215223b4a73462542913e6b3a8f3669328d2e672a8b26658e898a63868782617e857a5f7683945d9581,0x2a28264e002b942d2c2f2e313085326334013661380b3a5f3c093e5d4007425b44054643483500000021021d0419061508410a650c4f0e51105312551411162718591a1f1c1b1e179513240f7281747d767978757a297c237e4580478249844b864d88258a898c8b8e8d908f933f924a0322710d203d506d523b546b563958695a375c675e7360576283647f667b68776a4c6c33968791,0x294b0701031c3b1813143910110c37080f0435000d6a33660b62315e095a2f7252732d5056000000751e811a5b167f12590e7d0a57067b02556c796853647760515c6e584f5474054a2b22934d424e3e253a46362332492e212a47261f8e458a1d8643821b7e417a19763f9217243d2015484c4427406d3c91386b348f30692c8d2867908b8c658889846380877c617885945f9583965d,0x2c2a2850022f2e31303332873465360338633a0d3c613e0b405f4209445d460748454a3700000024731f061b08170a430c670e51105312551457161318291a5b1c211e1d201995156e117483767f787b7a777c2b7e2580478249844b864d884f8a6f8c8b8e8d908f26919341924c052d940f223f5201543d566d583b5a6b5c395e696075625964856681687d6a796c4e00359689272304,0x2b4d0903051a15163b12130e390a110637020f6c35680d6433600b5c317454752f5258000000774a4e1c5d1881145b107f0c59087d0457007b6a55667962535e705a515676074c2d24934f4450406f3c483825344b30232c49282190478c1f8845841d80437c1b784192196e3f22171e3d462942013e273a6d3691326b2e8f2a69268d8e678a8b866582897e637a8794619585965f2083,0x2e2c2a52043332353489366738053a653c0f3e63400d4261440b465f48094a474c390000006e7511241d0a190c450e69105312551457165918151a2b1c5d1e23201f221b95177013768578817a7d7c797e2d806f8249844b864d884f8a518c718e8d908f269128279343924e072f943130415403563f58015a3d5c6d5e3b606b6277645b668768836a7f6c7b00500237968b2925062108,0x2d4f0b0507183d1415103b0c130839041100376a0f6635620d5e3376567731545a000000794c50482b1a83165d12810e5b0a7f0659027d6c57687b645560725c535878094e2f6e9351465242713e4a3a6f364d32252e4b2a2326498e218a47861f82457e1d7a43921b70412419203f1c17440340293c013827346d30912c6b288f90698c8d8867848b80657c8994639587966122851e5f,0x302e2c540637368b38693a073c673e114065420f4463460d48614a0b4c494e3b0000007077136e43561b0e47106b125514571659185b1a171c2d1e5f20252221241d9519721578877a837c7f7e7b802f8271844b864d884f8a518c538e73908f269128272a2993459250093194333235340558415a035c3f5e01603d626d6479665d68896a856c81007d02520439968d2b6f08230a1f0c,0x2f510d07091617123d0e150a3b061302396c116837640f603578587933565c0000007b4e524a2d4605185f1483105d0c81085b047f00596a7d665762745e555a7a0b503170935348544473404c3c71384f346f304d2c25284b90238c4988218447801f7c45921d72436e1b22411e191a3f422b3e033a29360132272e6d2a91266b8e8f8a69868d82677e8b946595899663248720611c85,0x32302e56088d3a6b3c093e694013426744114665480f4a634c0d4e4b503d000000727915704558075a49126d14571659185b1a5d1c191e2f2061226f24236e1f951b74177a897c857e81807d82318473864d884f8a518c538e559075269128272a292c2b934792520b3394353437363938435c055e416003623f6401667b685f6a8b6c870083027f0454063b968f2d710a250c210e1d10,0x31530f090b143f10170c3d0815043b00136a39661162377a5a7b35585e0000007d50544c2f4807442d1685125f0e830a5d0681025b6c7f6859647660575c7c0d52337293554a564675424e3e733a513671324f2e6f2a4d26258e4b8a23864982217e47921f7445701d2443201b1c41181940053c2b3803342930012c27286d90918c6b888f8469808d9467958b96656e8922631e871a61,0x343230580a6d3e0b406b42154469461348674a114c654e0f504d523f000000747b1772475a095c455e011659185b1a5d1c5f1e1b2031226324716e257021951d76197c8b7e878083827f84338675884f8a518c538e559057267728272a292c2b2e2d934992540d3594373639383b3a8f3c076043620564416603687d6a616c8d0089028504810656083d96912f730c6f0e23101f124b14,0x3355110b0d12190e3f0a17063d02156c3b681364397c5c7d375a600000007f52564e314a09462f4207146110850c5f0883045d00816a5b667862595e7e0f54357493574c584877445040753c533873345130712c4f286f904d8c25884b8423804992217647721f6e45221d1e431a1b16413e2d3a05362b32032e292a0126278e6d8a91866b828f9469958d9667708b246520891c631887,0x3634325a0c0d426d4417466b48154a694c134e675011524f5441000000767d1974495c0b5e476009625b1a5d1c5f1e61201d223324656e73706f7223951f781b7e8d808982858481863588778a518c538e559057265928792a292c2b2e2d302f934b92560f379439383b3a3d3c913e0140456407664368056a7f6c63008f028b0487068308580a3f962731750e7110251221144d160318,0x3557130d0f10410c19083f0417003d6a15663b7e5e7f395c6200000081545850334c0b48314409402f12870e610a85065f02836c5d687a645b60801156377693594e5a4a79465242773e553a75365332732e512a71264f8e6f8a4d8625824b9223784974217047241f20451c1d1843141b3c07382d3405302b2c03282990018c27886d8491946b958f9669728d6e67228b1e651a891663,0x3836345c0e014619486d4a174c6b4e155069521354515643000000787f1b764b5e0d6049620b6447665f1e612063221f24356e6770757271742595217a1d808f828b8487868388378a798c538e5590572659285b2a7b2c2b2e2d302f3231934d92581139943b3a3d3c3f3e274003420f440968456a076c8100650291048d068908850a5a0c41962933771073126f1423164f18051a5d1c,0x3759150f110e1b0a410619023f6c17683d8060813b5e6400000083565a52354e0d4a33460b42313e0910630c8708610485005f6a7c665d628213583978935b505c4c7b4854447940573c773855347530532c73285190718c4f886f844d92257a4b762372496e2122471e1f1a45161d12433a2f3607322d2e052a2b26038e298a018627946d9591966b748f7069248d20671c8b18651489,0x3a38365e101b4a014c194e6d5017526b5415565358450000007a811d784d600f624b640d6649680b6a63226524216e37706972777473766f95237c1f8291848d868988858a398c7b8e5590572659285b2a5d2c7d2e2d302f32313433934f925a133b943d3c3f3e41402942054411460348476c09008302670427068f088b0a870c5c0e43962b357912751471162518511a071c5f1e6120,0x395b1711130c43081b044100196a3f8262833d606600000085585c5437500f4c35480d4433400b3c310e890a63068702616c7e685f6484155a3b7a935d525e4e7d4a56467b42593e793a57367732552e752a5326738e518a71864f926f7c4d7825744b7023244920211c47181f1445101d3809342f30072c2d2805902b8c03882994019527966d7691726b6e8f22691e8d1a67168b1265,0x3c3a386012034e1b50015219546d561758555a470000007c831f7a4f6211644d660f684b6a0d6c4900676e237039726b74797675787195257e218427868f888b8a878c3b8e7d90572659285b2a5d2c5f2e7f302f3231343336359351925c153d943f3e414043422b4407461348054a1d4c0b02850469062908910a8d0c890e5e1045962d377b14771673186f1a531c091e612063226524,0x3b5d1913150a1d0643021b6c418464853f6268000000875a5e563952114e374a0f4635420d3e333a0b0c650889046300806a616686175c3d7c935f5460507f4c58487d445b407b3c593879345730772c55287590538c73885192717e4f7a6f764d72256e4b22231e491a211647121f0e45363132092e2f2a07262d8e058a2b9403952996017827746d7091246b208f1c69188d1467108b,0x3e3c3a62141d5203541b560158195a575c490000007e85217c516413664f68116a4d6c0f004b020d0425723b746d767b78777a73956f8023862988918a8d8c898e3d907f2659285b2a5d2c5f2e61308132313433363538379353925e173f944140434245442d460948154a074c1f4e055087066b082b0a270c8f0e8b10601247962f397d167918751a711c551e0b2063226524676e6970,0x3d5f1b15170845041d00436a6687416420000000895c60583b541350394c114837440f40353c0d38330a8b066502826c636888195e3f7e9361566252814e5a4a7f465d427d3e5b3a7b365932792e572a7726558e758a53927380517c71784f746f704d2425864b1c231849142110470c1f340b30312c09282f90078c2d9405952b96037a29760172276e6d22911e6b1a8f1669128d0e67,0x403e3c641605561d58035a1b5c595e4b0000008087237e53661568516a136c4f0011024d040f0689083d7601787d7a797c7595718225882b8a278c8f8e8b903f2681285b2a5d2c5f2e61306332833433363538373a39935592601941944342454447462f480b4a174c094e215007521f546d0a2d0c290e91108d1262144996313b7f187b1a771c731e57200d226524676e69706b726f74,0x3f611d1719061f024588688943666c000000315e625a3d5615523b4e134a39461142373e0f3a35360d0867048b00656a8a1b604180936358645483505c4c81485f447f405d3c7d385b347b30592c79285790778c55927582537e737a517671724f6e6f224d1e251a4b162312490e210a4732332e0b2a8426098e2f9407952d96057c2b7803742970012427206d1c91186b148f10690c8d,0x42403e66181f5a055c1d5e5b604d000000828925805568176a536c1500510213044f0611088b0a010c037a7f7c7b7e779573846f8a2d8c298e91908d264128832a5d2c5f2e61306332653485363538373a393c3b935792621b4394454447464948314a0d4c194e0b5023520954215607582f0e2b1027128f1464164b96333d811a7d1c791e752059220f24676e69706b726d7471763f78,0x41631f191b04478a6a8b4568000000008d60645c3f5817543d50154c3b4813443940113c37380f3435068602676c8c1d62438293655a665685525e4e834a614681425f3e7f3a5d367d325b2e7b2a5926798e579277845580757c53787374517071244f206f1c4d1825144b10230c490821300d2c33280b90319409952f96077e2d7a05762b72036e2922011e271a6d1691126b0e8f0a69,0x444240681a075e1f605d624f000000848b6f82576a196c55001702530415065108130a8d0c030e3110817e7d8079957586718c2f8e2b9027268f28432a852c5f2e61306332653467368738373a393c3b3e3d935992641d4594474649484b4a334c0f4e1b500d5225540b562358095a215c2d122914911666184d96353f831c7f1e7b2077225b24116e69706b726d7401767378417a057c,0x4365211b1d8c6c8d476a020000008f62665e415a19563f52174e3d4a15463b42133e393a113637320f0469008e1f64458493675c685887546050854c634883446140813c5f387f345d307d2c5b287b90599279865782777e557a75765372736e5122711e4f1a6f164d12250e4b0a2306492e352a0d2633940b95319609802f7c07782d7405702b240320291c011827146d10910c6b0888,0x464442951c21625f6451000000868d716a596c1b005702190455061708530a150c8f0e051033122f147f827b847788738e31902d262928912a452c872e61306332653467366938893a393c3b3e3d403f935b92661f479449484b4a4d4c354e11501d520f546f560d58255a0b5c235e09602b162718681a4f963741851e81207d2279245d6e13706b726d7401760378757a437c077e8380,0x4567231d1f8f496c0400000091646860435c1b58415419503f4c17483d4415403b3c1338393411303702902166478693695e6a5a89566252874e654a85466342833e613a81365f327f2e5d2a7d265b927b8859847980577c77785574757053247320511c71184f146f104d0c25084b8e002c0f2835940d9533960b82317e097a2f7607722d6e05222b1e031a29160112270e6d0a8a066b,0x4846446c1e616653000000888f73865b001d0259041b065708190a550c170e91100712351431162d187d95798a759033262f282b2a272c472e893063326534673669386b3a8b3c3b3e3d403f4241935d92682149944b4a4d4c4f4e375013521f54115671580f5a6f5c0d5e25600b622364291a6a1c51963943872083227f247b6e5f7015726d7401760378057a777c457e098085828184,0x4769251f21260600000027666a62455e1d5a43561b52414e194a3f4617423d3e153a3b361332392e1123684988936b606c5c8b5864548950674c874865448540633c8338613481305f2c7f285d007d8a5b867b82597e797a57767772556e7522531e731a511671124f0e6f0a4d9002914b2a37940f9535960d8433800b7c317809742f7007242d20051c2b1803142910010c8c086d0492,0x4a48460020550000008a9175885d021f045b061d08590a1b0c570e191027120914371633182f1a2b1c7b8c77263528312a2d2c292e49308b326534673669386b3a6d3c8d3e3d403f42414443935f926a234b944d4c4f4e51503952155421561358735a115c715e0f606f620d64256663686c1e53963b4589228524816e7d706172177401760378057a077c797e47800b82878483867f95,0x496b6f216a00000029686c6447601f5c45581d5443501b4c414819443f40173c3d3815343b30132c394b8a932362005e8d5a66568b52694e894a67468742653e853a63368332612e812a5f927f8c5d887d845b807b7c59787974577077245520751c531873145110710c4f2604274d020894119537960f8635820d7e337a0b763172096e2f22071e2d1a05162b12030e8e0a010628256d,0x4c4a48020000008c27778a5f0421065d081f0a5b0c1d0e59101b1229140b163918351a311c2d1e00207928372a332c2f2e2b304b328d34673669386b3a6d3c013e8f403f4241444346459361226c254d944f4e515053523b5417562358155a755c135e7360116271640f666f68656a578e55963d478b24876e83707f72637419760378057a077c097e7b8049820d848986858881957d26,0x2326960000004b480046474445424340413e3f3c3d3a3b383936373435323330312e2f2c2d2a2b28292449229020211e1f1c1d1a1b181916171415121310110e0f0c0d0a0b080906070405020394016c6d6a6b686966676465626360615e5f5c5d5a5b585956575455525350514e4f4c4d9527254a8e8f8c8d8a8b888986878485828380817e7f7c7d7a7b787976777475727370716e6f,0x6e8b0000004c6b4a694867466544634261405f3e5d3c5b3a593857365534533251304f2e4d2c4b2a49968d2495228920871e851c831a81187f167d147b127910770e750c730a71086f062504230221001f6c1d6a1b681966176415621360115e0f5c0d5a0b580956075405520350014e6d2847264590438e418c3f8a3d883b86398437823580337e317c2f7a2d782b762974277291708f,0x9200000049462544234221401f3e1d3c1b3a193817361534133211300f2e0d2c0b2a0928072605900320961e471c451a431841163f143d123b10390e370c350a330831062f042d022b00296c276a91688f668d648b628960875e855c835a81587f567d547b527950774e754c734a71486f8e018c6d8a6b886986678465826380617e5f7c5d7a5b785976577455725370516e4f244d224b,0x6a25022300216c1f931d681b66196417621560135e115c0f5a0d580b56095407520550034e01264790458e438c418a3f883d863b8439823780357e337c317a2f782d762b7429722770916e8f248d228b20891e871c851a831881167f147d127b10790e770c750a730871066f04924c6d4a6b486946674465426340613e5f3c5d3a5b385936573455325330512e4f2c4d2a4b2849,0x6c6d942421221f201d1e1b1c191a17181516131411120f100d0e0b0c090a070805060304010293484546434441423f403d3e3b3c393a37383536333431322f302d2e2b2c292a272891268f908d8e8b8c898a87888586838481827f807d7e7b7c797a77787576737471726f70256e23006b92696a67686566636461625f605d5e5b5c595a57585556535451524f504d4e4b4c494a47] (by decide +kernel)

end CycSeven

theorem CycSeven.triA (n : ℕ) (hn : 31 ≤ n) (h : n % 24 = 7) :
    ∃ τ : Fin n → Equiv.Perm (Fin n), TriRot (fun i j => i ≠ j ∧ i.val + 1 ≠ j.val ∧ j.val + 1 ≠ i.val) τ := by
  obtain ⟨q, rfl⟩ : ∃ q, n = 24*q+2+5 := ⟨(n-7)/24, by omega⟩
  rcases (show q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 ∨ q = 6 ∨ 7 ≤ q by omega) with e | e | e | e | e | e | e
  · subst e; exact CycSeven.tri_31
  · subst e; exact CycSeven.tri_55
  · subst e; exact CycSeven.tri_79
  · subst e; exact CycSeven.tri_103
  · subst e; exact CycSeven.tri_127
  · subst e; exact CycSeven.tri_151
  · exact CycSeven.A.result q e

/-- The step for the orders n % 24 = 7. -/
theorem OMA.solution : OMA.R_oeis_a394083_R1_H3_R1_H1_R1.H1 := by
  intro n hn h
  obtain ⟨τ, hτ⟩ := CycSeven.triA n hn h
  obtain ⟨r, hr, hf⟩ := CycSevenBridge.cycle_of_tri (n := n) (by omega) τ hτ.cyc hτ.supp hτ.tri
  exact ⟨r, hr, by omega⟩
