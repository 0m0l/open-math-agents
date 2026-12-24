import OMAReductions.R_oeis_a394083_R1_H3_R1_H1_R1
import Mathlib

-- Step oeis-a394083.R1.H3.R1.H1.R1.H2: hypothesis H2 of reduction oeis-a394083.R1.H3.R1.H1.R1
-- Credit: @doncan-orozco

/-! The orders n % 24 = 19 of the complement of the n-cycle. A triangular rotation system of
K_n minus three paths comes from a cyclic pattern of index two on a ring, one added handle and a
few edge flips; deleting one edge from it leaves the cycle complement with the required faces.
Small orders are given as tables. -/

section
namespace CycNineteenBridge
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
end CycNineteenBridge
end

section
open Equiv

/-- `σ` is a rotation system of the graph `G` all of whose faces are triangles. -/
structure TriRot {V : Type} (G : V → V → Prop) (σ : V → Perm V) : Prop where
  cyc : ∀ v, (σ v).IsCycle
  supp : ∀ v u, σ v u ≠ u ↔ G v u
  tri : ∀ u v, G u v → σ (σ v u) v = u

namespace CycNineteen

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

end CycNineteen
end

section
open Equiv
namespace CycNineteen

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
end CycNineteen
end

section
open Equiv
namespace CycNineteen.B

def ph0 (q x : ℕ) : ℕ :=
  if x < 12*q+10 then
   if x < 6 then
    if x = 4 then 6*q+9 else
    if x = 2 then 12*q+9 else
    if x = 3 then 24*q+15 else
    if x = 5 then 24*q+16 else
    x
   else
    if x < 12*q+6 then
     if 12 ≤ x ∧ x ≤ 12*q+4 ∧ (x-(12))%4 = 0 then 7 + 2*((x-(12))/4) else
     if 6 ≤ x ∧ x ≤ 12*q-6 ∧ (x-(6))%4 = 0 then 12*q+11 + 2*((x-(6))/4) else
     if x < 6*q+8 then
      if 7 ≤ x ∧ x ≤ 6*q+3 ∧ (x-(7))%2 = 0 then 10 + 4*((x-(7))/2) else
      if x = 8 then 12*q+16 else
      if x = 6*q+5 then 24*q+10 else
      if x = 6*q+7 then 24*q+18 else
      x
     else
      if 6*q+11 ≤ x ∧ x ≤ 12*q+5 ∧ ((12*q+5)-x)%2 = 0 then 24*q+8 - 4*(((12*q+5)-x)/2) else
      if x = 12*q-2 then 12*q+6 else
      if x = 12*q+2 then 12*q-4 else
      if x = 6*q+9 then 24*q+17 else
      x
    else
     if x = 12*q+8 then 24*q+6 else
     if x = 12*q+7 then 24*q+12 else
     if x = 12*q+6 then 2 else
     if x = 12*q+9 then 18*q+13 else
     x
  else
   if x < 24*q+11 then
    if x < 12*q+11 then
     if x = 12*q+10 then 12*q+8 else
     x
    else
     if 12*q+12 ≤ x ∧ x ≤ 24*q+4 ∧ ((24*q+4)-x)%4 = 0 then 24*q+11 - 2*(((24*q+4)-x)/4) else
     if 12*q+22 ≤ x ∧ x ≤ 24*q+10 ∧ ((24*q+10)-x)%4 = 0 then 12*q+7 - 2*(((24*q+10)-x)/4) else
     if x < 18*q+8 then
      if 12*q+11 ≤ x ∧ x ≤ 18*q+5 ∧ (x-(12*q+11))%2 = 0 then 4 + 4*((x-(12*q+11))/2) else
      if x = 12*q+18 then 6 else
      if x = 12*q+14 then 6*q+7 else
      if x = 18*q+7 then 12*q else
      x
     else
      if 18*q+13 ≤ x ∧ x ≤ 24*q+9 ∧ ((24*q+9)-x)%2 = 0 then 24*q+2 - 4*(((24*q+9)-x)/2) else
      if x = 24*q+8 then 12*q+12 else
      if x = 18*q+11 then 18*q+7 else
      if x = 18*q+9 then 24*q+14 else
      x
   else
    if x < 24*q+15 then
     if x = 24*q+12 then 12*q+4 else
     if x = 24*q+11 then 18*q+11 else
     if x = 24*q+14 then 6*q+11 else
     x
    else
     if x = 24*q+15 then 18*q+9 else
     if x = 24*q+16 then 3 else
     if x = 24*q+17 then 5 else
     if x = 24*q+18 then 6*q+5 else
     x

def ph1 (q x : ℕ) : ℕ :=
  if x < 12*q+7 then
   if x < 6*q+5 then
    if x < 6*q+1 then
     if 3 ≤ x ∧ x ≤ 6*q-1 ∧ (x-(3))%2 = 0 then 24*q+7 - 2*((x-(3))/2) else
     if x < 4*q-3 then
      if 6 ≤ x ∧ x ≤ 4*q-6 ∧ (x-(6))%4 = 0 then 18*q+14 + 2*((x-(6))/4) else
      if 8 ≤ x ∧ x ≤ 4*q-4 ∧ (x-(8))%4 = 0 then 10*q+8 + 2*((x-(8))/4) else
      if x = 2 then 12*q+6 else
      if x = 4 then 10*q+6 else
      x
     else
      if 4*q+6 ≤ x ∧ x ≤ 6*q ∧ ((6*q)-x)%2 = 0 then 6*q+6 + 2*(((6*q)-x)/2) else
      if x = 4*q+2 then 18*q+12 else
      if x = 4*q then 12*q+4 else
      if x = 4*q-2 then 8*q+2 else
      if x = 4*q+4 then 20*q+16 else
      x
    else
     if x = 6*q+3 then 6*q else
     if x = 6*q+4 then 12*q+5 else
     if x = 6*q+1 then 18*q+10 else
     if x = 6*q+2 then 10*q+4 else
     x
   else
    if x < 12*q+4 then
     if 6*q+9 ≤ x ∧ x ≤ 12*q+3 ∧ ((12*q+3)-x)%2 = 0 then 12*q+9 + 2*(((12*q+3)-x)/2) else
     if x < 8*q+5 then
      if 6*q+6 ≤ x ∧ x ≤ 8*q ∧ (x-(6*q+6))%2 = 0 then 6*q-2 - 2*((x-(6*q+6))/2) else
      if x = 6*q+7 then 4 else
      if x = 8*q+4 then 20*q+14 else
      if x = 8*q+2 then 4*q else
      if x = 6*q+5 then 24*q+15 else
      x
     else
      if 10*q+6 ≤ x ∧ x ≤ 12*q ∧ (x-(10*q+6))%2 = 0 then 10*q - 2*((x-(10*q+6))/2) else
      if 8*q+6 ≤ x ∧ x ≤ 10*q ∧ ((10*q)-x)%2 = 0 then 24*q+6 - 4*(((10*q)-x)/2) else
      if x = 10*q+4 then 2 else
      if x = 10*q+2 then 24*q+10 else
      if x = 12*q+2 then 8*q+4 else
      x
    else
     if x = 12*q+5 then 12*q+7 else
     if x = 12*q+4 then 24*q+12 else
     if x = 12*q+6 then 6*q+4 else
     x
  else
   if x < 18*q+11 then
    if x < 18*q+9 then
     if 12*q+7 ≤ x ∧ x ≤ 18*q+1 ∧ (x-(12*q+7))%2 = 0 then 12*q+3 - 2*((x-(12*q+7))/2) else
     if x < 14*q+13 then
      if 12*q+12 ≤ x ∧ x ≤ 14*q+6 ∧ ((14*q+6)-x)%2 = 0 then 14*q+14 + 2*(((14*q+6)-x)/2) else
      if x = 14*q+10 then 20*q+12 else
      if x = 14*q+12 then 14*q+10 else
      if x = 12*q+10 then 16*q+10 else
      if x = 12*q+8 then 12*q+10 else
      if x = 14*q+8 then 14*q+12 else
      x
     else
      if x < 16*q+13 then
       if 14*q+14 ≤ x ∧ x ≤ 16*q+8 ∧ (x-(14*q+14))%2 = 0 then 6 + 4*((x-(14*q+14))/2) else
       if x = 16*q+12 then 20*q+10 else
       if x = 16*q+10 then 4*q-2 else
       x
      else
       if 16*q+14 ≤ x ∧ x ≤ 18*q+8 ∧ ((18*q+8)-x)%2 = 0 then 24*q+8 - 4*(((18*q+8)-x)/2) else
       if x = 18*q+7 then 6*q+7 else
       if x = 18*q+5 then 18*q+9 else
       if x = 18*q+3 then 24*q+14 else
       x
    else
     if x = 18*q+10 then 6*q+2 else
     if x = 18*q+9 then 24*q+18 else
     x
   else
    if x < 24*q+9 then
     if 18*q+11 ≤ x ∧ x ≤ 24*q+7 ∧ ((24*q+7)-x)%2 = 0 then 5 + 2*(((24*q+7)-x)/2) else
     if x < 20*q+13 then
      if 18*q+16 ≤ x ∧ x ≤ 20*q+10 ∧ (x-(18*q+16))%2 = 0 then 8 + 4*((x-(18*q+16))/2) else
      if x = 18*q+14 then 3 else
      if x = 20*q+12 then 16*q+12 else
      if x = 18*q+12 then 12*q+8 else
      x
     else
      if 20*q+18 ≤ x ∧ x ≤ 24*q+6 ∧ ((24*q+6)-x)%4 = 0 then 18*q+8 - 2*(((24*q+6)-x)/4) else
      if 20*q+20 ≤ x ∧ x ≤ 24*q+8 ∧ ((24*q+8)-x)%4 = 0 then 14*q+8 - 2*(((24*q+8)-x)/4) else
      if x = 20*q+14 then 4*q+2 else
      if x = 20*q+16 then 12*q+12 else
      x
    else
     if x < 24*q+13 then
      if x = 24*q+10 then 6*q+3 else
      if x = 24*q+12 then 10*q+2 else
      if x = 24*q+11 then 24*q+16 else
      if x = 24*q+9 then 24*q+17 else
      x
     else
      if x = 24*q+14 then 6*q+5 else
      if x = 24*q+15 then 24*q+11 else
      if x = 24*q+16 then 24*q+9 else
      if x = 24*q+17 then 18*q+5 else
      if x = 24*q+18 then 18*q+7 else
      x

def ph (q p x : ℕ) : ℕ := if p = 0 then ph0 q x else ph1 q x

lemma phz (q x : ℕ) : ph q 0 x = ph0 q x := rfl
lemma pho (q x : ℕ) : ph q 1 x = ph1 q x := rfl

def D (q j p : ℕ) : ℕ :=
  if j = 0 then (if p = 0 then 18*q+9 else 18*q+3)
  else if j = 1 then (if p = 0 then 3 else 6*q+5)
  else if j = 2 then (if p = 0 then 5 else 24*q+11)
  else if j = 3 then (if p = 0 then 6*q+9 else 24*q+9)
  else if j = 4 then (if p = 0 then 6*q+7 else 18*q+9)
  else 0

lemma z0 (q : ℕ) (hq : 5 ≤ q) (x : ℕ) (hx : ¬ dom (24*q+14) x) : ph0 q x = x := by
  unfold dom at hx
  unfold ph0
  by_cases h : x < 12*q+10
  · refine (if_pos h).trans ?_
    by_cases h : x < 6
    · refine (if_pos h).trans ?_
      iterate 4 refine (if_neg (by omega)).trans ?_
      rfl
    · refine (if_neg h).trans ?_
      by_cases h : x < 12*q+6
      · refine (if_pos h).trans ?_
        iterate 2 refine (if_neg (by omega)).trans ?_
        by_cases h : x < 6*q+8
        · refine (if_pos h).trans ?_
          iterate 4 refine (if_neg (by omega)).trans ?_
          rfl
        · refine (if_neg h).trans ?_
          iterate 4 refine (if_neg (by omega)).trans ?_
          rfl
      · refine (if_neg h).trans ?_
        iterate 4 refine (if_neg (by omega)).trans ?_
        rfl
  · refine (if_neg h).trans ?_
    by_cases h : x < 24*q+11
    · refine (if_pos h).trans ?_
      by_cases h : x < 12*q+11
      · refine (if_pos h).trans ?_
        iterate 1 refine (if_neg (by omega)).trans ?_
        rfl
      · refine (if_neg h).trans ?_
        iterate 2 refine (if_neg (by omega)).trans ?_
        by_cases h : x < 18*q+8
        · refine (if_pos h).trans ?_
          iterate 4 refine (if_neg (by omega)).trans ?_
          rfl
        · refine (if_neg h).trans ?_
          iterate 4 refine (if_neg (by omega)).trans ?_
          rfl
    · refine (if_neg h).trans ?_
      by_cases h : x < 24*q+15
      · refine (if_pos h).trans ?_
        iterate 3 refine (if_neg (by omega)).trans ?_
        rfl
      · refine (if_neg h).trans ?_
        iterate 4 refine (if_neg (by omega)).trans ?_
        rfl

lemma z1 (q : ℕ) (hq : 5 ≤ q) (x : ℕ) (hx : ¬ dom (24*q+14) x) : ph1 q x = x := by
  unfold dom at hx
  unfold ph1
  by_cases h : x < 12*q+7
  · refine (if_pos h).trans ?_
    by_cases h : x < 6*q+5
    · refine (if_pos h).trans ?_
      by_cases h : x < 6*q+1
      · refine (if_pos h).trans ?_
        iterate 1 refine (if_neg (by omega)).trans ?_
        by_cases h : x < 4*q-3
        · refine (if_pos h).trans ?_
          iterate 4 refine (if_neg (by omega)).trans ?_
          rfl
        · refine (if_neg h).trans ?_
          iterate 5 refine (if_neg (by omega)).trans ?_
          rfl
      · refine (if_neg h).trans ?_
        iterate 4 refine (if_neg (by omega)).trans ?_
        rfl
    · refine (if_neg h).trans ?_
      by_cases h : x < 12*q+4
      · refine (if_pos h).trans ?_
        iterate 1 refine (if_neg (by omega)).trans ?_
        by_cases h : x < 8*q+5
        · refine (if_pos h).trans ?_
          iterate 5 refine (if_neg (by omega)).trans ?_
          rfl
        · refine (if_neg h).trans ?_
          iterate 5 refine (if_neg (by omega)).trans ?_
          rfl
      · refine (if_neg h).trans ?_
        iterate 3 refine (if_neg (by omega)).trans ?_
        rfl
  · refine (if_neg h).trans ?_
    by_cases h : x < 18*q+11
    · refine (if_pos h).trans ?_
      by_cases h : x < 18*q+9
      · refine (if_pos h).trans ?_
        iterate 1 refine (if_neg (by omega)).trans ?_
        by_cases h : x < 14*q+13
        · refine (if_pos h).trans ?_
          iterate 6 refine (if_neg (by omega)).trans ?_
          rfl
        · refine (if_neg h).trans ?_
          by_cases h : x < 16*q+13
          · refine (if_pos h).trans ?_
            iterate 3 refine (if_neg (by omega)).trans ?_
            rfl
          · refine (if_neg h).trans ?_
            iterate 4 refine (if_neg (by omega)).trans ?_
            rfl
      · refine (if_neg h).trans ?_
        iterate 2 refine (if_neg (by omega)).trans ?_
        rfl
    · refine (if_neg h).trans ?_
      by_cases h : x < 24*q+9
      · refine (if_pos h).trans ?_
        iterate 1 refine (if_neg (by omega)).trans ?_
        by_cases h : x < 20*q+13
        · refine (if_pos h).trans ?_
          iterate 4 refine (if_neg (by omega)).trans ?_
          rfl
        · refine (if_neg h).trans ?_
          iterate 4 refine (if_neg (by omega)).trans ?_
          rfl
      · refine (if_neg h).trans ?_
        by_cases h : x < 24*q+13
        · refine (if_pos h).trans ?_
          iterate 4 refine (if_neg (by omega)).trans ?_
          rfl
        · refine (if_neg h).trans ?_
          iterate 5 refine (if_neg (by omega)).trans ?_
          rfl

lemma l0 (q : ℕ) (hq : 5 ≤ q) (j : ℕ) (hj : j < q-2) :
    ph q 1 (6*q - 2*j) = 6*q+6 + 2*j ∧ ph q 1 (6 + 4*j) = 18*q+14 + 2*j ∧ ph q 1 (18*q+8 - 2*j) = 24*q+8 - 4*j := by
  refine ⟨?_, ?_, ?_⟩
  · rw [pho]
    unfold ph1
    iterate 3 refine (if_pos (by omega)).trans ?_
    iterate 2 refine (if_neg (by omega)).trans ?_
    exact (if_pos (by omega)).trans (by omega)
  · rw [pho]
    unfold ph1
    iterate 3 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    exact (if_pos (by omega)).trans (by omega)
  · rw [pho]
    unfold ph1
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 2 refine (if_pos (by omega)).trans ?_
    iterate 3 refine (if_neg (by omega)).trans ?_
    exact (if_pos (by omega)).trans (by omega)

lemma l1 (q : ℕ) (hq : 5 ≤ q) (j : ℕ) (hj : j < q-2) :
    ph q 1 (6*q+6 + 2*j) = 6*q-2 - 2*j ∧ ph q 1 (24*q+6 - 4*j) = 18*q+8 - 2*j ∧ ph q 1 (18*q+16 + 2*j) = 8 + 4*j := by
  refine ⟨?_, ?_, ?_⟩
  · rw [pho]
    unfold ph1
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    exact (if_pos (by omega)).trans (by omega)
  · rw [pho]
    unfold ph1
    iterate 2 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 2 refine (if_neg (by omega)).trans ?_
    exact (if_pos (by omega)).trans (by omega)
  · rw [pho]
    unfold ph1
    iterate 2 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    exact (if_pos (by omega)).trans (by omega)

lemma l2 (q : ℕ) (hq : 5 ≤ q) (j : ℕ) (hj : j < q-2) :
    ph q 1 (10*q+6 + 2*j) = 10*q - 2*j ∧ ph q 1 (24*q+8 - 4*j) = 14*q+8 - 2*j ∧ ph q 1 (14*q+14 + 2*j) = 6 + 4*j := by
  refine ⟨?_, ?_, ?_⟩
  · rw [pho]
    unfold ph1
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 2 refine (if_neg (by omega)).trans ?_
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
    iterate 2 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    exact (if_pos (by omega)).trans (by omega)

lemma l3 (q : ℕ) (hq : 5 ≤ q) (j : ℕ) (hj : j < q-2) :
    ph q 1 (8 + 4*j) = 10*q+8 + 2*j ∧ ph q 1 (10*q - 2*j) = 24*q+6 - 4*j ∧ ph q 1 (14*q+6 - 2*j) = 14*q+14 + 2*j := by
  refine ⟨?_, ?_, ?_⟩
  · rw [pho]
    unfold ph1
    iterate 3 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    exact (if_pos (by omega)).trans (by omega)
  · rw [pho]
    unfold ph1
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 3 refine (if_neg (by omega)).trans ?_
    exact (if_pos (by omega)).trans (by omega)
  · rw [pho]
    unfold ph1
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 2 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    exact (if_pos (by omega)).trans (by omega)

lemma l4 (q : ℕ) (hq : 5 ≤ q) (j : ℕ) (hj : j < 3*q-1) :
    ph q 0 (24*q+4 - 4*j) = 24*q+11 - 2*j ∧ ph q 0 (7 + 2*j) = 10 + 4*j ∧ ph q 1 (3 + 2*j) = 24*q+7 - 2*j := by
  refine ⟨?_, ?_, ?_⟩
  · rw [phz]
    unfold ph0
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    exact (if_pos (by omega)).trans (by omega)
  · rw [phz]
    unfold ph0
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 2 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    exact (if_pos (by omega)).trans (by omega)
  · rw [pho]
    unfold ph1
    iterate 3 refine (if_pos (by omega)).trans ?_
    exact (if_pos (by omega)).trans (by omega)

lemma l5 (q : ℕ) (hq : 5 ≤ q) (j : ℕ) (hj : j < 3*q-1) :
    ph q 0 (12 + 4*j) = 7 + 2*j ∧ ph q 0 (24*q+9 - 2*j) = 24*q+2 - 4*j ∧ ph q 1 (24*q+7 - 2*j) = 5 + 2*j := by
  refine ⟨?_, ?_, ?_⟩
  · rw [phz]
    unfold ph0
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    exact (if_pos (by omega)).trans (by omega)
  · rw [phz]
    unfold ph0
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 4 refine (if_neg (by omega)).trans ?_
    exact (if_pos (by omega)).trans (by omega)
  · rw [pho]
    unfold ph1
    iterate 2 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    exact (if_pos (by omega)).trans (by omega)

lemma l6 (q : ℕ) (hq : 5 ≤ q) (j : ℕ) (hj : j < 3*q-2) :
    ph q 0 (24*q+10 - 4*j) = 12*q+7 - 2*j ∧ ph q 0 (12*q+11 + 2*j) = 4 + 4*j ∧ ph q 1 (12*q+7 + 2*j) = 12*q+3 - 2*j := by
  refine ⟨?_, ?_, ?_⟩
  · rw [phz]
    unfold ph0
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 2 refine (if_neg (by omega)).trans ?_
    exact (if_pos (by omega)).trans (by omega)
  · rw [phz]
    unfold ph0
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 3 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    exact (if_pos (by omega)).trans (by omega)
  · rw [pho]
    unfold ph1
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 2 refine (if_pos (by omega)).trans ?_
    exact (if_pos (by omega)).trans (by omega)

lemma l7 (q : ℕ) (hq : 5 ≤ q) (j : ℕ) (hj : j < 3*q-2) :
    ph q 0 (6 + 4*j) = 12*q+11 + 2*j ∧ ph q 0 (12*q+5 - 2*j) = 24*q+8 - 4*j ∧ ph q 1 (12*q+3 - 2*j) = 12*q+9 + 2*j := by
  refine ⟨?_, ?_, ?_⟩
  · rw [phz]
    unfold ph0
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    exact (if_pos (by omega)).trans (by omega)
  · rw [phz]
    unfold ph0
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 3 refine (if_neg (by omega)).trans ?_
    exact (if_pos (by omega)).trans (by omega)
  · rw [pho]
    unfold ph1
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    exact (if_pos (by omega)).trans (by omega)

lemma l8 (q : ℕ) (hq : 5 ≤ q) :
    ph q 0 (8) = 12*q+16 ∧ ph q 0 (12*q+8) = 24*q+6 ∧ ph q 0 (12*q-2) = 12*q+6 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [phz]
    unfold ph0
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 2 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phz]
    unfold ph0
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 2 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phz]
    unfold ph0
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 4 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

lemma l9 (q : ℕ) (hq : 5 ≤ q) :
    ph q 0 (12*q+18) = 6 ∧ ph q 0 (12*q+2) = 12*q-4 ∧ ph q 0 (24*q+8) = 12*q+12 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [phz]
    unfold ph0
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 3 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phz]
    unfold ph0
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 5 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phz]
    unfold ph0
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 5 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

lemma l10 (q : ℕ) (hq : 5 ≤ q) :
    ph q 0 (12*q+14) = 6*q+7 ∧ ph q 0 (18*q+7) = 12*q ∧ ph q 1 (18*q+7) = 6*q+7 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [phz]
    unfold ph0
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 3 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 2 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phz]
    unfold ph0
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 3 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 3 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [pho]
    unfold ph1
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 2 refine (if_pos (by omega)).trans ?_
    iterate 4 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

lemma l11 (q : ℕ) (hq : 5 ≤ q) :
    ph q 0 (4) = 6*q+9 ∧ ph q 0 (6*q+5) = 24*q+10 ∧ ph q 1 (18*q+5) = 18*q+9 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [phz]
    unfold ph0
    iterate 2 refine (if_pos (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phz]
    unfold ph0
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 2 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 2 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [pho]
    unfold ph1
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 2 refine (if_pos (by omega)).trans ?_
    iterate 5 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

lemma l12 (q : ℕ) (hq : 5 ≤ q) :
    ph q 0 (2) = 12*q+9 ∧ ph q 0 (12*q+7) = 24*q+12 ∧ ph q 1 (12*q+5) = 12*q+7 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [phz]
    unfold ph0
    iterate 2 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phz]
    unfold ph0
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 3 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [pho]
    unfold ph1
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 2 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

lemma l13 (q : ℕ) (hq : 5 ≤ q) :
    ph q 0 (12*q+6) = 2 ∧ ph q 0 (12*q+10) = 12*q+8 ∧ ph q 0 (24*q+12) = 12*q+4 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [phz]
    unfold ph0
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 4 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phz]
    unfold ph0
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 2 refine (if_pos (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phz]
    unfold ph0
    iterate 2 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    exact if_pos (by omega)

lemma l14 (q : ℕ) (hq : 5 ≤ q) :
    ph q 0 (24*q+11) = 18*q+11 ∧ ph q 1 (18*q+14) = 3 ∧ ph q 1 (6*q+3) = 6*q := by
  refine ⟨?_, ?_, ?_⟩
  · rw [phz]
    unfold ph0
    iterate 2 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [pho]
    unfold ph1
    iterate 2 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [pho]
    unfold ph1
    iterate 2 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

lemma l15 (q : ℕ) (hq : 5 ≤ q) :
    ph q 0 (18*q+11) = 18*q+7 ∧ ph q 1 (24*q+10) = 6*q+3 ∧ ph q 1 (6*q+7) = 4 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [phz]
    unfold ph0
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 6 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [pho]
    unfold ph1
    iterate 3 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [pho]
    unfold ph1
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

lemma l16 (q : ℕ) (hq : 5 ≤ q) :
    ph q 0 (12*q+9) = 18*q+13 ∧ ph q 1 (6*q+4) = 12*q+5 ∧ ph q 1 (6*q+1) = 18*q+10 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [phz]
    unfold ph0
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 5 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [pho]
    unfold ph1
    iterate 2 refine (if_pos (by omega)).trans ?_
    iterate 2 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [pho]
    unfold ph1
    iterate 2 refine (if_pos (by omega)).trans ?_
    iterate 3 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

lemma l17 (q : ℕ) (hq : 5 ≤ q) :
    ph q 1 (6*q+2) = 10*q+4 ∧ ph q 1 (4*q+2) = 18*q+12 ∧ ph q 1 (14*q+10) = 20*q+12 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [pho]
    unfold ph1
    iterate 2 refine (if_pos (by omega)).trans ?_
    iterate 4 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [pho]
    unfold ph1
    iterate 3 refine (if_pos (by omega)).trans ?_
    iterate 3 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [pho]
    unfold ph1
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 2 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

lemma l18 (q : ℕ) (hq : 5 ≤ q) :
    ph q 1 (24*q+12) = 10*q+2 ∧ ph q 1 (10*q+4) = 2 ∧ ph q 1 (14*q+12) = 14*q+10 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [pho]
    unfold ph1
    iterate 3 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [pho]
    unfold ph1
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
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

lemma l19 (q : ℕ) (hq : 5 ≤ q) :
    ph q 1 (12*q+10) = 16*q+10 ∧ ph q 1 (4*q) = 12*q+4 ∧ ph q 1 (8*q+4) = 20*q+14 := by
  refine ⟨?_, ?_, ?_⟩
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
    iterate 3 refine (if_pos (by omega)).trans ?_
    iterate 4 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [pho]
    unfold ph1
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 2 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

lemma l20 (q : ℕ) (hq : 5 ≤ q) :
    ph q 1 (16*q+12) = 20*q+10 ∧ ph q 1 (4*q-2) = 8*q+2 ∧ ph q 1 (4*q+4) = 20*q+16 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [pho]
    unfold ph1
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 2 refine (if_pos (by omega)).trans ?_
    iterate 2 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [pho]
    unfold ph1
    iterate 3 refine (if_pos (by omega)).trans ?_
    iterate 5 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [pho]
    unfold ph1
    iterate 3 refine (if_pos (by omega)).trans ?_
    iterate 6 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

lemma l21 (q : ℕ) (hq : 5 ≤ q) :
    ph q 1 (2) = 12*q+6 ∧ ph q 1 (12*q+4) = 24*q+12 ∧ ph q 1 (12*q+8) = 12*q+10 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [pho]
    unfold ph1
    iterate 3 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 2 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [pho]
    unfold ph1
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 3 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [pho]
    unfold ph1
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 2 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 4 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

lemma l22 (q : ℕ) (hq : 5 ≤ q) :
    ph q 1 (14*q+8) = 14*q+12 ∧ ph q 1 (4) = 10*q+6 ∧ ph q 1 (10*q+2) = 24*q+10 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [pho]
    unfold ph1
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 2 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 5 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [pho]
    unfold ph1
    iterate 3 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 3 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [pho]
    unfold ph1
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 5 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

lemma l23 (q : ℕ) (hq : 5 ≤ q) :
    ph q 1 (8*q+2) = 4*q ∧ ph q 1 (20*q+12) = 16*q+12 ∧ ph q 1 (20*q+14) = 4*q+2 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [pho]
    unfold ph1
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 3 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [pho]
    unfold ph1
    iterate 2 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 2 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [pho]
    unfold ph1
    iterate 2 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 4 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

lemma l24 (q : ℕ) (hq : 5 ≤ q) :
    ph q 1 (16*q+10) = 4*q-2 ∧ ph q 1 (12*q+2) = 8*q+4 ∧ ph q 1 (20*q+16) = 12*q+12 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [pho]
    unfold ph1
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 2 refine (if_pos (by omega)).trans ?_
    iterate 2 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 2 refine (if_neg (by omega)).trans ?_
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
    iterate 2 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 5 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

lemma l25 (q : ℕ) (hq : 5 ≤ q) :
    ph q 1 (18*q+10) = 6*q+2 ∧ ph q 1 (12*q+6) = 6*q+4 ∧ ph q 1 (18*q+12) = 12*q+8 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [pho]
    unfold ph1
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [pho]
    unfold ph1
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 4 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [pho]
    unfold ph1
    iterate 2 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 3 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

lemma l26 (q : ℕ) (hq : 5 ≤ q) :
    ph q 0 (18*q+9) = 24*q+14 ∧ ph q 1 (24*q+14) = 6*q+5 := by
  refine ⟨?_, ?_⟩
  · rw [phz]
    unfold ph0
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 7 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [pho]
    unfold ph1
    iterate 4 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

lemma l27 (q : ℕ) (hq : 5 ≤ q) :
    ph q 1 (18*q+3) = 24*q+14 ∧ ph q 0 (24*q+14) = 6*q+11 := by
  refine ⟨?_, ?_⟩
  · rw [pho]
    unfold ph1
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 2 refine (if_pos (by omega)).trans ?_
    iterate 6 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phz]
    unfold ph0
    iterate 2 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 2 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

lemma l28 (q : ℕ) (hq : 5 ≤ q) :
    ph q 0 (3) = 24*q+15 ∧ ph q 1 (24*q+15) = 24*q+11 := by
  refine ⟨?_, ?_⟩
  · rw [phz]
    unfold ph0
    iterate 2 refine (if_pos (by omega)).trans ?_
    iterate 2 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [pho]
    unfold ph1
    iterate 5 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

lemma l29 (q : ℕ) (hq : 5 ≤ q) :
    ph q 1 (6*q+5) = 24*q+15 ∧ ph q 0 (24*q+15) = 18*q+9 := by
  refine ⟨?_, ?_⟩
  · rw [pho]
    unfold ph1
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 4 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phz]
    unfold ph0
    iterate 3 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

lemma l30 (q : ℕ) (hq : 5 ≤ q) :
    ph q 0 (5) = 24*q+16 ∧ ph q 1 (24*q+16) = 24*q+9 := by
  refine ⟨?_, ?_⟩
  · rw [phz]
    unfold ph0
    iterate 2 refine (if_pos (by omega)).trans ?_
    iterate 3 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [pho]
    unfold ph1
    iterate 6 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

lemma l31 (q : ℕ) (hq : 5 ≤ q) :
    ph q 1 (24*q+11) = 24*q+16 ∧ ph q 0 (24*q+16) = 3 := by
  refine ⟨?_, ?_⟩
  · rw [pho]
    unfold ph1
    iterate 3 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 2 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phz]
    unfold ph0
    iterate 4 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

lemma l32 (q : ℕ) (hq : 5 ≤ q) :
    ph q 0 (6*q+9) = 24*q+17 ∧ ph q 1 (24*q+17) = 18*q+5 := by
  refine ⟨?_, ?_⟩
  · rw [phz]
    unfold ph0
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 6 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [pho]
    unfold ph1
    iterate 7 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

lemma l33 (q : ℕ) (hq : 5 ≤ q) :
    ph q 1 (24*q+9) = 24*q+17 ∧ ph q 0 (24*q+17) = 5 := by
  refine ⟨?_, ?_⟩
  · rw [pho]
    unfold ph1
    iterate 3 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 3 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phz]
    unfold ph0
    iterate 5 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

lemma l34 (q : ℕ) (hq : 5 ≤ q) :
    ph q 0 (6*q+7) = 24*q+18 ∧ ph q 1 (24*q+18) = 18*q+7 := by
  refine ⟨?_, ?_⟩
  · rw [phz]
    unfold ph0
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 2 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 3 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [pho]
    unfold ph1
    iterate 8 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

lemma l35 (q : ℕ) (hq : 5 ≤ q) :
    ph q 1 (18*q+9) = 24*q+18 ∧ ph q 0 (24*q+18) = 6*q+5 := by
  refine ⟨?_, ?_⟩
  · rw [pho]
    unfold ph1
    iterate 1 refine (if_neg (by omega)).trans ?_
    iterate 1 refine (if_pos (by omega)).trans ?_
    iterate 2 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)
  · rw [phz]
    unfold ph0
    iterate 6 refine (if_neg (by omega)).trans ?_
    exact if_pos (by omega)

lemma f0 (q : ℕ) (hq : 5 ≤ q) (j : ℕ) (hj : j < q-2) :
    FF (24*q+14) (ph q) (D q) 1 (6*q - 2*j) ∧ FF (24*q+14) (ph q) (D q) 1 (6 + 4*j) ∧ FF (24*q+14) (ph q) (D q) 1 (18*q+8 - 2*j) :=
  tri3 (by omega) (l0 q hq j hj) (by omega) (by omega) (by omega)

lemma f1 (q : ℕ) (hq : 5 ≤ q) (j : ℕ) (hj : j < q-2) :
    FF (24*q+14) (ph q) (D q) 1 (6*q+6 + 2*j) ∧ FF (24*q+14) (ph q) (D q) 1 (24*q+6 - 4*j) ∧ FF (24*q+14) (ph q) (D q) 1 (18*q+16 + 2*j) :=
  tri3 (by omega) (l1 q hq j hj) (by omega) (by omega) (by omega)

lemma f2 (q : ℕ) (hq : 5 ≤ q) (j : ℕ) (hj : j < q-2) :
    FF (24*q+14) (ph q) (D q) 1 (10*q+6 + 2*j) ∧ FF (24*q+14) (ph q) (D q) 1 (24*q+8 - 4*j) ∧ FF (24*q+14) (ph q) (D q) 1 (14*q+14 + 2*j) :=
  tri3 (by omega) (l2 q hq j hj) (by omega) (by omega) (by omega)

lemma f3 (q : ℕ) (hq : 5 ≤ q) (j : ℕ) (hj : j < q-2) :
    FF (24*q+14) (ph q) (D q) 1 (8 + 4*j) ∧ FF (24*q+14) (ph q) (D q) 1 (10*q - 2*j) ∧ FF (24*q+14) (ph q) (D q) 1 (14*q+6 - 2*j) :=
  tri3 (by omega) (l3 q hq j hj) (by omega) (by omega) (by omega)

lemma f4 (q : ℕ) (hq : 5 ≤ q) (j : ℕ) (hj : j < 3*q-1) :
    FF (24*q+14) (ph q) (D q) 0 (24*q+4 - 4*j) ∧ FF (24*q+14) (ph q) (D q) 0 (7 + 2*j) ∧ FF (24*q+14) (ph q) (D q) 1 (3 + 2*j) :=
  tri3 (by omega) (l4 q hq j hj) (by omega) (by omega) (by omega)

lemma f5 (q : ℕ) (hq : 5 ≤ q) (j : ℕ) (hj : j < 3*q-1) :
    FF (24*q+14) (ph q) (D q) 0 (12 + 4*j) ∧ FF (24*q+14) (ph q) (D q) 0 (24*q+9 - 2*j) ∧ FF (24*q+14) (ph q) (D q) 1 (24*q+7 - 2*j) :=
  tri3 (by omega) (l5 q hq j hj) (by omega) (by omega) (by omega)

lemma f6 (q : ℕ) (hq : 5 ≤ q) (j : ℕ) (hj : j < 3*q-2) :
    FF (24*q+14) (ph q) (D q) 0 (24*q+10 - 4*j) ∧ FF (24*q+14) (ph q) (D q) 0 (12*q+11 + 2*j) ∧ FF (24*q+14) (ph q) (D q) 1 (12*q+7 + 2*j) :=
  tri3 (by omega) (l6 q hq j hj) (by omega) (by omega) (by omega)

lemma f7 (q : ℕ) (hq : 5 ≤ q) (j : ℕ) (hj : j < 3*q-2) :
    FF (24*q+14) (ph q) (D q) 0 (6 + 4*j) ∧ FF (24*q+14) (ph q) (D q) 0 (12*q+5 - 2*j) ∧ FF (24*q+14) (ph q) (D q) 1 (12*q+3 - 2*j) :=
  tri3 (by omega) (l7 q hq j hj) (by omega) (by omega) (by omega)

lemma f8 (q : ℕ) (hq : 5 ≤ q) :
    FF (24*q+14) (ph q) (D q) 0 (8) ∧ FF (24*q+14) (ph q) (D q) 0 (12*q+8) ∧ FF (24*q+14) (ph q) (D q) 0 (12*q-2) :=
  tri3 (by omega) (l8 q hq) (by omega) (by omega) (by omega)

lemma f9 (q : ℕ) (hq : 5 ≤ q) :
    FF (24*q+14) (ph q) (D q) 0 (12*q+18) ∧ FF (24*q+14) (ph q) (D q) 0 (12*q+2) ∧ FF (24*q+14) (ph q) (D q) 0 (24*q+8) :=
  tri3 (by omega) (l9 q hq) (by omega) (by omega) (by omega)

lemma f10 (q : ℕ) (hq : 5 ≤ q) :
    FF (24*q+14) (ph q) (D q) 0 (12*q+14) ∧ FF (24*q+14) (ph q) (D q) 0 (18*q+7) ∧ FF (24*q+14) (ph q) (D q) 1 (18*q+7) :=
  tri3 (by omega) (l10 q hq) (by omega) (by omega) (by omega)

lemma f11 (q : ℕ) (hq : 5 ≤ q) :
    FF (24*q+14) (ph q) (D q) 0 (4) ∧ FF (24*q+14) (ph q) (D q) 0 (6*q+5) ∧ FF (24*q+14) (ph q) (D q) 1 (18*q+5) :=
  tri3 (by omega) (l11 q hq) (by omega) (by omega) (by omega)

lemma f12 (q : ℕ) (hq : 5 ≤ q) :
    FF (24*q+14) (ph q) (D q) 0 (2) ∧ FF (24*q+14) (ph q) (D q) 0 (12*q+7) ∧ FF (24*q+14) (ph q) (D q) 1 (12*q+5) :=
  tri3 (by omega) (l12 q hq) (by omega) (by omega) (by omega)

lemma f13 (q : ℕ) (hq : 5 ≤ q) :
    FF (24*q+14) (ph q) (D q) 0 (12*q+6) ∧ FF (24*q+14) (ph q) (D q) 0 (12*q+10) ∧ FF (24*q+14) (ph q) (D q) 0 (24*q+12) :=
  tri3 (by omega) (l13 q hq) (by omega) (by omega) (by omega)

lemma f14 (q : ℕ) (hq : 5 ≤ q) :
    FF (24*q+14) (ph q) (D q) 0 (24*q+11) ∧ FF (24*q+14) (ph q) (D q) 1 (18*q+14) ∧ FF (24*q+14) (ph q) (D q) 1 (6*q+3) :=
  tri3 (by omega) (l14 q hq) (by omega) (by omega) (by omega)

lemma f15 (q : ℕ) (hq : 5 ≤ q) :
    FF (24*q+14) (ph q) (D q) 0 (18*q+11) ∧ FF (24*q+14) (ph q) (D q) 1 (24*q+10) ∧ FF (24*q+14) (ph q) (D q) 1 (6*q+7) :=
  tri3 (by omega) (l15 q hq) (by omega) (by omega) (by omega)

lemma f16 (q : ℕ) (hq : 5 ≤ q) :
    FF (24*q+14) (ph q) (D q) 0 (12*q+9) ∧ FF (24*q+14) (ph q) (D q) 1 (6*q+4) ∧ FF (24*q+14) (ph q) (D q) 1 (6*q+1) :=
  tri3 (by omega) (l16 q hq) (by omega) (by omega) (by omega)

lemma f17 (q : ℕ) (hq : 5 ≤ q) :
    FF (24*q+14) (ph q) (D q) 1 (6*q+2) ∧ FF (24*q+14) (ph q) (D q) 1 (4*q+2) ∧ FF (24*q+14) (ph q) (D q) 1 (14*q+10) :=
  tri3 (by omega) (l17 q hq) (by omega) (by omega) (by omega)

lemma f18 (q : ℕ) (hq : 5 ≤ q) :
    FF (24*q+14) (ph q) (D q) 1 (24*q+12) ∧ FF (24*q+14) (ph q) (D q) 1 (10*q+4) ∧ FF (24*q+14) (ph q) (D q) 1 (14*q+12) :=
  tri3 (by omega) (l18 q hq) (by omega) (by omega) (by omega)

lemma f19 (q : ℕ) (hq : 5 ≤ q) :
    FF (24*q+14) (ph q) (D q) 1 (12*q+10) ∧ FF (24*q+14) (ph q) (D q) 1 (4*q) ∧ FF (24*q+14) (ph q) (D q) 1 (8*q+4) :=
  tri3 (by omega) (l19 q hq) (by omega) (by omega) (by omega)

lemma f20 (q : ℕ) (hq : 5 ≤ q) :
    FF (24*q+14) (ph q) (D q) 1 (16*q+12) ∧ FF (24*q+14) (ph q) (D q) 1 (4*q-2) ∧ FF (24*q+14) (ph q) (D q) 1 (4*q+4) :=
  tri3 (by omega) (l20 q hq) (by omega) (by omega) (by omega)

lemma f21 (q : ℕ) (hq : 5 ≤ q) :
    FF (24*q+14) (ph q) (D q) 1 (2) ∧ FF (24*q+14) (ph q) (D q) 1 (12*q+4) ∧ FF (24*q+14) (ph q) (D q) 1 (12*q+8) :=
  tri3 (by omega) (l21 q hq) (by omega) (by omega) (by omega)

lemma f22 (q : ℕ) (hq : 5 ≤ q) :
    FF (24*q+14) (ph q) (D q) 1 (14*q+8) ∧ FF (24*q+14) (ph q) (D q) 1 (4) ∧ FF (24*q+14) (ph q) (D q) 1 (10*q+2) :=
  tri3 (by omega) (l22 q hq) (by omega) (by omega) (by omega)

lemma f23 (q : ℕ) (hq : 5 ≤ q) :
    FF (24*q+14) (ph q) (D q) 1 (8*q+2) ∧ FF (24*q+14) (ph q) (D q) 1 (20*q+12) ∧ FF (24*q+14) (ph q) (D q) 1 (20*q+14) :=
  tri3 (by omega) (l23 q hq) (by omega) (by omega) (by omega)

lemma f24 (q : ℕ) (hq : 5 ≤ q) :
    FF (24*q+14) (ph q) (D q) 1 (16*q+10) ∧ FF (24*q+14) (ph q) (D q) 1 (12*q+2) ∧ FF (24*q+14) (ph q) (D q) 1 (20*q+16) :=
  tri3 (by omega) (l24 q hq) (by omega) (by omega) (by omega)

lemma f25 (q : ℕ) (hq : 5 ≤ q) :
    FF (24*q+14) (ph q) (D q) 1 (18*q+10) ∧ FF (24*q+14) (ph q) (D q) 1 (12*q+6) ∧ FF (24*q+14) (ph q) (D q) 1 (18*q+12) :=
  tri3 (by omega) (l25 q hq) (by omega) (by omega) (by omega)

lemma f26 (q : ℕ) (hq : 5 ≤ q) :
    FF (24*q+14) (ph q) (D q) 0 (18*q+9) ∧ FF (24*q+14) (ph q) (D q) 1 (24*q+14) :=
  tri2 (j := 0) (by omega) (by omega) ⟨(l26 q hq).1, (l26 q hq).2.trans (by omega)⟩ (by unfold D; simp) (by omega) (by omega)

lemma f27 (q : ℕ) (hq : 5 ≤ q) :
    FF (24*q+14) (ph q) (D q) 1 (18*q+3) ∧ FF (24*q+14) (ph q) (D q) 0 (24*q+14) :=
  tri2 (j := 0) (by omega) (by omega) ⟨(l27 q hq).1, (l27 q hq).2.trans (by omega)⟩ (by unfold D; simp) (by omega) (by omega)

lemma f28 (q : ℕ) (hq : 5 ≤ q) :
    FF (24*q+14) (ph q) (D q) 0 (3) ∧ FF (24*q+14) (ph q) (D q) 1 (24*q+15) :=
  tri2 (j := 1) (by omega) (by omega) ⟨(l28 q hq).1, (l28 q hq).2.trans (by omega)⟩ (by unfold D; simp) (by omega) (by omega)

lemma f29 (q : ℕ) (hq : 5 ≤ q) :
    FF (24*q+14) (ph q) (D q) 1 (6*q+5) ∧ FF (24*q+14) (ph q) (D q) 0 (24*q+15) :=
  tri2 (j := 1) (by omega) (by omega) ⟨(l29 q hq).1, (l29 q hq).2.trans (by omega)⟩ (by unfold D; simp) (by omega) (by omega)

lemma f30 (q : ℕ) (hq : 5 ≤ q) :
    FF (24*q+14) (ph q) (D q) 0 (5) ∧ FF (24*q+14) (ph q) (D q) 1 (24*q+16) :=
  tri2 (j := 2) (by omega) (by omega) ⟨(l30 q hq).1, (l30 q hq).2.trans (by omega)⟩ (by unfold D; simp) (by omega) (by omega)

lemma f31 (q : ℕ) (hq : 5 ≤ q) :
    FF (24*q+14) (ph q) (D q) 1 (24*q+11) ∧ FF (24*q+14) (ph q) (D q) 0 (24*q+16) :=
  tri2 (j := 2) (by omega) (by omega) ⟨(l31 q hq).1, (l31 q hq).2.trans (by omega)⟩ (by unfold D; simp) (by omega) (by omega)

lemma f32 (q : ℕ) (hq : 5 ≤ q) :
    FF (24*q+14) (ph q) (D q) 0 (6*q+9) ∧ FF (24*q+14) (ph q) (D q) 1 (24*q+17) :=
  tri2 (j := 3) (by omega) (by omega) ⟨(l32 q hq).1, (l32 q hq).2.trans (by omega)⟩ (by unfold D; simp) (by omega) (by omega)

lemma f33 (q : ℕ) (hq : 5 ≤ q) :
    FF (24*q+14) (ph q) (D q) 1 (24*q+9) ∧ FF (24*q+14) (ph q) (D q) 0 (24*q+17) :=
  tri2 (j := 3) (by omega) (by omega) ⟨(l33 q hq).1, (l33 q hq).2.trans (by omega)⟩ (by unfold D; simp) (by omega) (by omega)

lemma f34 (q : ℕ) (hq : 5 ≤ q) :
    FF (24*q+14) (ph q) (D q) 0 (6*q+7) ∧ FF (24*q+14) (ph q) (D q) 1 (24*q+18) :=
  tri2 (j := 4) (by omega) (by omega) ⟨(l34 q hq).1, (l34 q hq).2.trans (by omega)⟩ (by unfold D; simp) (by omega) (by omega)

lemma f35 (q : ℕ) (hq : 5 ≤ q) :
    FF (24*q+14) (ph q) (D q) 1 (18*q+9) ∧ FF (24*q+14) (ph q) (D q) 0 (24*q+18) :=
  tri2 (j := 4) (by omega) (by omega) ⟨(l35 q hq).1, (l35 q hq).2.trans (by omega)⟩ (by unfold D; simp) (by omega) (by omega)

end CycNineteen.B
end

section
open Equiv
namespace CycNineteen.B

/-- Every dart of a ring vertex of parity 0 lies on a ladder or in the core. -/
lemma cov0 (q : ℕ) (hq : 7 ≤ q) (P : ℕ → Prop)
    (h4_0 : ∀ j, j < 3*q-1 → P (24*q+4 - 4*j))
    (h4_1 : ∀ j, j < 3*q-1 → P (7 + 2*j))
    (h5_0 : ∀ j, j < 3*q-1 → P (12 + 4*j))
    (h5_1 : ∀ j, j < 3*q-1 → P (24*q+9 - 2*j))
    (h6_0 : ∀ j, j < 3*q-2 → P (24*q+10 - 4*j))
    (h6_1 : ∀ j, j < 3*q-2 → P (12*q+11 + 2*j))
    (h7_0 : ∀ j, j < 3*q-2 → P (6 + 4*j))
    (h7_1 : ∀ j, j < 3*q-2 → P (12*q+5 - 2*j))
    (k8_0 : P (8)) (k8_1 : P (12*q+8)) (k8_2 : P (12*q-2)) (k9_0 : P (12*q+18)) (k9_1 : P (12*q+2)) (k9_2 : P (24*q+8)) (k10_0 : P (12*q+14)) (k10_1 : P (18*q+7)) (k11_0 : P (4)) (k11_1 : P (6*q+5)) (k12_0 : P (2)) (k12_1 : P (12*q+7)) (k13_0 : P (12*q+6)) (k13_1 : P (12*q+10)) (k13_2 : P (24*q+12)) (k14_0 : P (24*q+11)) (k15_0 : P (18*q+11)) (k16_0 : P (12*q+9)) (k26_0 : P (18*q+9)) (k27_1 : P (24*q+14)) (k28_0 : P (3)) (k29_1 : P (24*q+15)) (k30_0 : P (5)) (k31_1 : P (24*q+16)) (k32_0 : P (6*q+9)) (k33_1 : P (24*q+17)) (k34_0 : P (6*q+7)) (k35_1 : P (24*q+18))
    (x : ℕ) (hx : dom (24*q+14) x) : P x := by
  have cst : ∀ {a b : ℕ}, P a → a = b → P b := fun h e => e ▸ h
  rcases hx with ⟨hlo, hx⟩ | ⟨hlo, hx⟩
  · rcases (show (2 ≤ x ∧ x < 12) ∨ (12 ≤ x ∧ x < 6*q+4) ∨ (6*q+4 ≤ x ∧ x < 6*q+11) ∨ (6*q+11 ≤ x ∧ x < 12*q-5) ∨ (12*q-5 ≤ x ∧ x < 12*q+22) ∨ (12*q+22 ≤ x ∧ x < 18*q+6) ∨ (18*q+6 ≤ x ∧ x < 18*q+13) ∨ (18*q+13 ≤ x ∧ x < 24*q+5) ∨ (24*q+5 ≤ x ∧ x < 24*q+13) by omega) with hr | hr | hr | hr | hr | hr | hr | hr | hr
    · rcases (show x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 6 ∨ x = 7 ∨ x = 8 ∨ x = 9 ∨ x = 10 ∨ x = 11 by omega) with e | e | e | e | e | e | e | e | e | e
      · exact cst k12_0 (by omega)
      · exact cst k28_0 (by omega)
      · exact cst k11_0 (by omega)
      · exact cst k30_0 (by omega)
      · exact cst (h7_0 (0) (by omega)) (by omega)
      · exact cst (h4_1 (0) (by omega)) (by omega)
      · exact cst k8_0 (by omega)
      · exact cst (h4_1 (1) (by omega)) (by omega)
      · exact cst (h7_0 (1) (by omega)) (by omega)
      · exact cst (h4_1 (2) (by omega)) (by omega)
    · rcases (show x%4 = 0 ∨ x%4 = 1 ∨ x%4 = 2 ∨ x%4 = 3 by omega) with e | e | e | e
      · exact cst (h5_0 ((x-(12))/4) (by omega)) (by omega)
      · exact cst (h4_1 ((x-(7))/2) (by omega)) (by omega)
      · exact cst (h7_0 ((x-(6))/4) (by omega)) (by omega)
      · exact cst (h4_1 ((x-(7))/2) (by omega)) (by omega)
    · rcases (show x = 6*q+4 ∨ x = 6*q+5 ∨ x = 6*q+6 ∨ x = 6*q+7 ∨ x = 6*q+8 ∨ x = 6*q+9 ∨ x = 6*q+10 by omega) with e | e | e | e | e | e | e
      · rcases (show q%2 = 0 ∨ q%2 = 1 by omega) with c | c
        · exact cst (h5_0 ((x-(12))/4) (by omega)) (by omega)
        · exact cst (h7_0 ((x-(6))/4) (by omega)) (by omega)
      · exact cst k11_1 (by omega)
      · rcases (show q%2 = 0 ∨ q%2 = 1 by omega) with c | c
        · exact cst (h7_0 ((x-(6))/4) (by omega)) (by omega)
        · exact cst (h5_0 ((x-(12))/4) (by omega)) (by omega)
      · exact cst k34_0 (by omega)
      · rcases (show q%2 = 0 ∨ q%2 = 1 by omega) with c | c
        · exact cst (h5_0 ((x-(12))/4) (by omega)) (by omega)
        · exact cst (h7_0 ((x-(6))/4) (by omega)) (by omega)
      · exact cst k32_0 (by omega)
      · rcases (show q%2 = 0 ∨ q%2 = 1 by omega) with c | c
        · exact cst (h7_0 ((x-(6))/4) (by omega)) (by omega)
        · exact cst (h5_0 ((x-(12))/4) (by omega)) (by omega)
    · rcases (show x%4 = 0 ∨ x%4 = 1 ∨ x%4 = 2 ∨ x%4 = 3 by omega) with e | e | e | e
      · exact cst (h5_0 ((x-(12))/4) (by omega)) (by omega)
      · exact cst (h7_1 (((12*q+5)-x)/2) (by omega)) (by omega)
      · exact cst (h7_0 ((x-(6))/4) (by omega)) (by omega)
      · exact cst (h7_1 (((12*q+5)-x)/2) (by omega)) (by omega)
    · rcases (show x = 12*q-5 ∨ x = 12*q-4 ∨ x = 12*q-3 ∨ x = 12*q-2 ∨ x = 12*q-1 ∨ x = 12*q ∨ x = 12*q+1 ∨ x = 12*q+2 ∨ x = 12*q+3 ∨ x = 12*q+4 ∨ x = 12*q+5 ∨ x = 12*q+6 ∨ x = 12*q+7 ∨ x = 12*q+8 ∨ x = 12*q+9 ∨ x = 12*q+10 ∨ x = 12*q+11 ∨ x = 12*q+12 ∨ x = 12*q+13 ∨ x = 12*q+14 ∨ x = 12*q+15 ∨ x = 12*q+16 ∨ x = 12*q+17 ∨ x = 12*q+18 ∨ x = 12*q+19 ∨ x = 12*q+20 ∨ x = 12*q+21 by omega) with e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e
      · exact cst (h7_1 (5) (by omega)) (by omega)
      · exact cst (h5_0 (3*q-4) (by omega)) (by omega)
      · exact cst (h7_1 (4) (by omega)) (by omega)
      · exact cst k8_2 (by omega)
      · exact cst (h7_1 (3) (by omega)) (by omega)
      · exact cst (h5_0 (3*q-3) (by omega)) (by omega)
      · exact cst (h7_1 (2) (by omega)) (by omega)
      · exact cst k9_1 (by omega)
      · exact cst (h7_1 (1) (by omega)) (by omega)
      · exact cst (h5_0 (3*q-2) (by omega)) (by omega)
      · exact cst (h7_1 (0) (by omega)) (by omega)
      · exact cst k13_0 (by omega)
      · exact cst k12_1 (by omega)
      · exact cst k8_1 (by omega)
      · exact cst k16_0 (by omega)
      · exact cst k13_1 (by omega)
      · exact cst (h6_1 (0) (by omega)) (by omega)
      · exact cst (h4_0 (3*q-2) (by omega)) (by omega)
      · exact cst (h6_1 (1) (by omega)) (by omega)
      · exact cst k10_0 (by omega)
      · exact cst (h6_1 (2) (by omega)) (by omega)
      · exact cst (h4_0 (3*q-3) (by omega)) (by omega)
      · exact cst (h6_1 (3) (by omega)) (by omega)
      · exact cst k9_0 (by omega)
      · exact cst (h6_1 (4) (by omega)) (by omega)
      · exact cst (h4_0 (3*q-4) (by omega)) (by omega)
      · exact cst (h6_1 (5) (by omega)) (by omega)
    · rcases (show x%4 = 0 ∨ x%4 = 1 ∨ x%4 = 2 ∨ x%4 = 3 by omega) with e | e | e | e
      · exact cst (h4_0 (((24*q+4)-x)/4) (by omega)) (by omega)
      · exact cst (h6_1 ((x-(12*q+11))/2) (by omega)) (by omega)
      · exact cst (h6_0 (((24*q+10)-x)/4) (by omega)) (by omega)
      · exact cst (h6_1 ((x-(12*q+11))/2) (by omega)) (by omega)
    · rcases (show x = 18*q+6 ∨ x = 18*q+7 ∨ x = 18*q+8 ∨ x = 18*q+9 ∨ x = 18*q+10 ∨ x = 18*q+11 ∨ x = 18*q+12 by omega) with e | e | e | e | e | e | e
      · rcases (show q%2 = 0 ∨ q%2 = 1 by omega) with c | c
        · exact cst (h6_0 (((24*q+10)-x)/4) (by omega)) (by omega)
        · exact cst (h4_0 (((24*q+4)-x)/4) (by omega)) (by omega)
      · exact cst k10_1 (by omega)
      · rcases (show q%2 = 0 ∨ q%2 = 1 by omega) with c | c
        · exact cst (h4_0 (((24*q+4)-x)/4) (by omega)) (by omega)
        · exact cst (h6_0 (((24*q+10)-x)/4) (by omega)) (by omega)
      · exact cst k26_0 (by omega)
      · rcases (show q%2 = 0 ∨ q%2 = 1 by omega) with c | c
        · exact cst (h6_0 (((24*q+10)-x)/4) (by omega)) (by omega)
        · exact cst (h4_0 (((24*q+4)-x)/4) (by omega)) (by omega)
      · exact cst k15_0 (by omega)
      · rcases (show q%2 = 0 ∨ q%2 = 1 by omega) with c | c
        · exact cst (h4_0 (((24*q+4)-x)/4) (by omega)) (by omega)
        · exact cst (h6_0 (((24*q+10)-x)/4) (by omega)) (by omega)
    · rcases (show x%4 = 0 ∨ x%4 = 1 ∨ x%4 = 2 ∨ x%4 = 3 by omega) with e | e | e | e
      · exact cst (h4_0 (((24*q+4)-x)/4) (by omega)) (by omega)
      · exact cst (h5_1 (((24*q+9)-x)/2) (by omega)) (by omega)
      · exact cst (h6_0 (((24*q+10)-x)/4) (by omega)) (by omega)
      · exact cst (h5_1 (((24*q+9)-x)/2) (by omega)) (by omega)
    · rcases (show x = 24*q+5 ∨ x = 24*q+6 ∨ x = 24*q+7 ∨ x = 24*q+8 ∨ x = 24*q+9 ∨ x = 24*q+10 ∨ x = 24*q+11 ∨ x = 24*q+12 by omega) with e | e | e | e | e | e | e | e
      · exact cst (h5_1 (2) (by omega)) (by omega)
      · exact cst (h6_0 (1) (by omega)) (by omega)
      · exact cst (h5_1 (1) (by omega)) (by omega)
      · exact cst k9_2 (by omega)
      · exact cst (h5_1 (0) (by omega)) (by omega)
      · exact cst (h6_0 (0) (by omega)) (by omega)
      · exact cst k14_0 (by omega)
      · exact cst k13_2 (by omega)
  · rcases (show x = 24*q+14 ∨ x = 24*q+15 ∨ x = 24*q+16 ∨ x = 24*q+17 ∨ x = 24*q+18 by omega) with e | e | e | e | e
    · exact cst k27_1 (by omega)
    · exact cst k29_1 (by omega)
    · exact cst k31_1 (by omega)
    · exact cst k33_1 (by omega)
    · exact cst k35_1 (by omega)

lemma facts0 (q : ℕ) (hq : 7 ≤ q) (x : ℕ) (hx : dom (24*q+14) x) : FF (24*q+14) (ph q) (D q) 0 x :=
  cov0 q hq (fun x => FF (24*q+14) (ph q) (D q) 0 x)
    (fun j hj => (f4 q (by omega) j hj).1)
    (fun j hj => (f4 q (by omega) j hj).2.1)
    (fun j hj => (f5 q (by omega) j hj).1)
    (fun j hj => (f5 q (by omega) j hj).2.1)
    (fun j hj => (f6 q (by omega) j hj).1)
    (fun j hj => (f6 q (by omega) j hj).2.1)
    (fun j hj => (f7 q (by omega) j hj).1)
    (fun j hj => (f7 q (by omega) j hj).2.1)
    (f8 q (by omega)).1
    (f8 q (by omega)).2.1
    (f8 q (by omega)).2.2
    (f9 q (by omega)).1
    (f9 q (by omega)).2.1
    (f9 q (by omega)).2.2
    (f10 q (by omega)).1
    (f10 q (by omega)).2.1
    (f11 q (by omega)).1
    (f11 q (by omega)).2.1
    (f12 q (by omega)).1
    (f12 q (by omega)).2.1
    (f13 q (by omega)).1
    (f13 q (by omega)).2.1
    (f13 q (by omega)).2.2
    (f14 q (by omega)).1
    (f15 q (by omega)).1
    (f16 q (by omega)).1
    (f26 q (by omega)).1
    (f27 q (by omega)).2
    (f28 q (by omega)).1
    (f29 q (by omega)).2
    (f30 q (by omega)).1
    (f31 q (by omega)).2
    (f32 q (by omega)).1
    (f33 q (by omega)).2
    (f34 q (by omega)).1
    (f35 q (by omega)).2
    x hx

end CycNineteen.B
end

section
open Equiv
namespace CycNineteen.B

set_option maxHeartbeats 4000000 in
theorem conn0 (q : ℕ) (hq : 7 ≤ q) (R : ℕ → ℕ → Prop) (hR : Equivalence R)
    (st : ∀ x, dom (24*q+14) x → R x (ph q 0 x)) :
    ∀ y, dom (24*q+14) y → R 2 y := by
  have cst : ∀ {a b a' b' : ℕ}, R a b → a = a' → b = b' → R a' b' := fun h e1 e2 => e1 ▸ e2 ▸ h
  have tr : ∀ {a b c : ℕ}, R a b → R b c → R a c := fun h1 h2 => hR.trans h1 h2
  have e4_0 : ∀ j, j < 3*q-1 → R (24*q+4 - 4*j) (24*q+11 - 2*j) := by
    intro j hj
    exact cst (st (24*q+4 - 4*j) (by unfold dom; omega)) rfl (l4 q (by omega) j hj).1
  have e4_1 : ∀ j, j < 3*q-1 → R (7 + 2*j) (10 + 4*j) := by
    intro j hj
    exact cst (st (7 + 2*j) (by unfold dom; omega)) rfl (l4 q (by omega) j hj).2.1
  have e5_0 : ∀ j, j < 3*q-1 → R (12 + 4*j) (7 + 2*j) := by
    intro j hj
    exact cst (st (12 + 4*j) (by unfold dom; omega)) rfl (l5 q (by omega) j hj).1
  have e5_1 : ∀ j, j < 3*q-1 → R (24*q+9 - 2*j) (24*q+2 - 4*j) := by
    intro j hj
    exact cst (st (24*q+9 - 2*j) (by unfold dom; omega)) rfl (l5 q (by omega) j hj).2.1
  have e6_0 : ∀ j, j < 3*q-2 → R (24*q+10 - 4*j) (12*q+7 - 2*j) := by
    intro j hj
    exact cst (st (24*q+10 - 4*j) (by unfold dom; omega)) rfl (l6 q (by omega) j hj).1
  have e6_1 : ∀ j, j < 3*q-2 → R (12*q+11 + 2*j) (4 + 4*j) := by
    intro j hj
    exact cst (st (12*q+11 + 2*j) (by unfold dom; omega)) rfl (l6 q (by omega) j hj).2.1
  have e7_0 : ∀ j, j < 3*q-2 → R (6 + 4*j) (12*q+11 + 2*j) := by
    intro j hj
    exact cst (st (6 + 4*j) (by unfold dom; omega)) rfl (l7 q (by omega) j hj).1
  have e7_1 : ∀ j, j < 3*q-2 → R (12*q+5 - 2*j) (24*q+8 - 4*j) := by
    intro j hj
    exact cst (st (12*q+5 - 2*j) (by unfold dom; omega)) rfl (l7 q (by omega) j hj).2.1
  have g4_0 : ∀ j, j + 1 < 3*q-3 → R (24*q+4 - 4*(j+1)) (24*q+4 - 4*(j+0)) := by
    intro j hj
    have w0 : R (24*q+4 - 4*(j+1)) (24*q+11 - 2*(j+1)) := cst (e4_0 (j+1) (by omega)) (by omega) (by omega)
    have w1 : R (24*q+11 - 2*(j+1)) (24*q+2 - 4*(j+0)) := cst (e5_1 (j+0) (by omega)) (by omega) (by omega)
    have w2 : R (24*q+2 - 4*(j+0)) (12*q+7 - 2*(j+2)) := cst (e6_0 (j+2) (by omega)) (by omega) (by omega)
    have w3 : R (12*q+7 - 2*(j+2)) (24*q+8 - 4*(j+1)) := cst (e7_1 (j+1) (by omega)) (by omega) (by omega)
    exact cst (tr (tr (tr w0 w1) w2) w3) rfl (by omega)
  have G4_0 : ∀ j, j + 1 ≤ 3*q-3 → R (24*q+4 - 4*(0)) (24*q+4 - 4*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g4_0 j (by omega)
      exact tr i (cst (hR.symm w) (by omega) (by omega))
  have g4_1 : ∀ j, j + 1 < 3*q-3 → R (7 + 2*(j+1)) (7 + 2*(j+0)) := by
    intro j hj
    have w0 : R (7 + 2*(j+1)) (10 + 4*(j+1)) := cst (e4_1 (j+1) (by omega)) (by omega) (by omega)
    have w1 : R (10 + 4*(j+1)) (12*q+11 + 2*(j+2)) := cst (e7_0 (j+2) (by omega)) (by omega) (by omega)
    have w2 : R (12*q+11 + 2*(j+2)) (4 + 4*(j+2)) := cst (e6_1 (j+2) (by omega)) (by omega) (by omega)
    have w3 : R (4 + 4*(j+2)) (7 + 2*(j+0)) := cst (e5_0 (j+0) (by omega)) (by omega) (by omega)
    exact cst (tr (tr (tr w0 w1) w2) w3) rfl (by omega)
  have G4_1 : ∀ j, j + 1 ≤ 3*q-3 → R (7 + 2*(0)) (7 + 2*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g4_1 j (by omega)
      exact tr i (cst (hR.symm w) (by omega) (by omega))
  have g5_0 : ∀ j, j + 1 < 3*q-3 → R (12 + 4*(j+1)) (12 + 4*(j+0)) := by
    intro j hj
    have w0 : R (12 + 4*(j+1)) (7 + 2*(j+1)) := cst (e5_0 (j+1) (by omega)) (by omega) (by omega)
    have w1 : R (7 + 2*(j+1)) (10 + 4*(j+1)) := cst (e4_1 (j+1) (by omega)) (by omega) (by omega)
    have w2 : R (10 + 4*(j+1)) (12*q+11 + 2*(j+2)) := cst (e7_0 (j+2) (by omega)) (by omega) (by omega)
    have w3 : R (12*q+11 + 2*(j+2)) (4 + 4*(j+2)) := cst (e6_1 (j+2) (by omega)) (by omega) (by omega)
    exact cst (tr (tr (tr w0 w1) w2) w3) rfl (by omega)
  have G5_0 : ∀ j, j + 1 ≤ 3*q-3 → R (12 + 4*(0)) (12 + 4*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g5_0 j (by omega)
      exact tr i (cst (hR.symm w) (by omega) (by omega))
  have g5_1 : ∀ j, j + 1 < 3*q-4 → R (24*q+9 - 2*(j+1)) (24*q+9 - 2*(j+0)) := by
    intro j hj
    have w0 : R (24*q+9 - 2*(j+1)) (24*q+2 - 4*(j+1)) := cst (e5_1 (j+1) (by omega)) (by omega) (by omega)
    have w1 : R (24*q+2 - 4*(j+1)) (12*q+7 - 2*(j+3)) := cst (e6_0 (j+3) (by omega)) (by omega) (by omega)
    have w2 : R (12*q+7 - 2*(j+3)) (24*q+8 - 4*(j+2)) := cst (e7_1 (j+2) (by omega)) (by omega) (by omega)
    have w3 : R (24*q+8 - 4*(j+2)) (24*q+11 - 2*(j+1)) := cst (e4_0 (j+1) (by omega)) (by omega) (by omega)
    exact cst (tr (tr (tr w0 w1) w2) w3) rfl (by omega)
  have G5_1 : ∀ j, j + 1 ≤ 3*q-4 → R (24*q+9 - 2*(0)) (24*q+9 - 2*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g5_1 j (by omega)
      exact tr i (cst (hR.symm w) (by omega) (by omega))
  have g6_0 : ∀ j, j + 3 < 3*q-2 → R (24*q+10 - 4*(j+3)) (24*q+10 - 4*(j+2)) := by
    intro j hj
    have w0 : R (24*q+10 - 4*(j+3)) (12*q+7 - 2*(j+3)) := cst (e6_0 (j+3) (by omega)) (by omega) (by omega)
    have w1 : R (12*q+7 - 2*(j+3)) (24*q+8 - 4*(j+2)) := cst (e7_1 (j+2) (by omega)) (by omega) (by omega)
    have w2 : R (24*q+8 - 4*(j+2)) (24*q+11 - 2*(j+1)) := cst (e4_0 (j+1) (by omega)) (by omega) (by omega)
    have w3 : R (24*q+11 - 2*(j+1)) (24*q+2 - 4*(j+0)) := cst (e5_1 (j+0) (by omega)) (by omega) (by omega)
    exact cst (tr (tr (tr w0 w1) w2) w3) rfl (by omega)
  have G6_0 : ∀ j, j + 3 ≤ 3*q-2 → R (24*q+10 - 4*(2)) (24*q+10 - 4*(j+2)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g6_0 j (by omega)
      exact tr i (cst (hR.symm w) (by omega) (by omega))
  have g6_1 : ∀ j, j + 2 < 3*q-2 → R (12*q+11 + 2*(j+2)) (12*q+11 + 2*(j+1)) := by
    intro j hj
    have w0 : R (12*q+11 + 2*(j+2)) (4 + 4*(j+2)) := cst (e6_1 (j+2) (by omega)) (by omega) (by omega)
    have w1 : R (4 + 4*(j+2)) (7 + 2*(j+0)) := cst (e5_0 (j+0) (by omega)) (by omega) (by omega)
    have w2 : R (7 + 2*(j+0)) (10 + 4*(j+0)) := cst (e4_1 (j+0) (by omega)) (by omega) (by omega)
    have w3 : R (10 + 4*(j+0)) (12*q+11 + 2*(j+1)) := cst (e7_0 (j+1) (by omega)) (by omega) (by omega)
    exact cst (tr (tr (tr w0 w1) w2) w3) rfl (by omega)
  have G6_1 : ∀ j, j + 2 ≤ 3*q-2 → R (12*q+11 + 2*(1)) (12*q+11 + 2*(j+1)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g6_1 j (by omega)
      exact tr i (cst (hR.symm w) (by omega) (by omega))
  have g7_0 : ∀ j, j + 2 < 3*q-2 → R (6 + 4*(j+2)) (6 + 4*(j+1)) := by
    intro j hj
    have w0 : R (6 + 4*(j+2)) (12*q+11 + 2*(j+2)) := cst (e7_0 (j+2) (by omega)) (by omega) (by omega)
    have w1 : R (12*q+11 + 2*(j+2)) (4 + 4*(j+2)) := cst (e6_1 (j+2) (by omega)) (by omega) (by omega)
    have w2 : R (4 + 4*(j+2)) (7 + 2*(j+0)) := cst (e5_0 (j+0) (by omega)) (by omega) (by omega)
    have w3 : R (7 + 2*(j+0)) (10 + 4*(j+0)) := cst (e4_1 (j+0) (by omega)) (by omega) (by omega)
    exact cst (tr (tr (tr w0 w1) w2) w3) rfl (by omega)
  have G7_0 : ∀ j, j + 2 ≤ 3*q-2 → R (6 + 4*(1)) (6 + 4*(j+1)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g7_0 j (by omega)
      exact tr i (cst (hR.symm w) (by omega) (by omega))
  have g7_1 : ∀ j, j + 2 < 3*q-2 → R (12*q+5 - 2*(j+2)) (12*q+5 - 2*(j+1)) := by
    intro j hj
    have w0 : R (12*q+5 - 2*(j+2)) (24*q+8 - 4*(j+2)) := cst (e7_1 (j+2) (by omega)) (by omega) (by omega)
    have w1 : R (24*q+8 - 4*(j+2)) (24*q+11 - 2*(j+1)) := cst (e4_0 (j+1) (by omega)) (by omega) (by omega)
    have w2 : R (24*q+11 - 2*(j+1)) (24*q+2 - 4*(j+0)) := cst (e5_1 (j+0) (by omega)) (by omega) (by omega)
    have w3 : R (24*q+2 - 4*(j+0)) (12*q+7 - 2*(j+2)) := cst (e6_0 (j+2) (by omega)) (by omega) (by omega)
    exact cst (tr (tr (tr w0 w1) w2) w3) rfl (by omega)
  have G7_1 : ∀ j, j + 2 ≤ 3*q-2 → R (12*q+5 - 2*(1)) (12*q+5 - 2*(j+1)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g7_1 j (by omega)
      exact tr i (cst (hR.symm w) (by omega) (by omega))
  have n0 : R 2 (2) := hR.refl _
  have n1 : R 2 (12*q+9) := tr n0 (cst (st (2) (by unfold dom; omega)) rfl (l12 q (by omega)).1 : R (2) (12*q+9))
  have n2 : R 2 (12*q+6) := tr n0 (hR.symm (cst (st (12*q+6) (by unfold dom; omega)) rfl (l13 q (by omega)).1 : R (12*q+6) (2)))
  have n3 : R 2 (18*q+13) := tr n1 (cst (st (12*q+9) (by unfold dom; omega)) rfl (l16 q (by omega)).1 : R (12*q+9) (18*q+13))
  have n4 : R 2 (12*q-2) := tr n2 (hR.symm (cst (st (12*q-2) (by unfold dom; omega)) rfl (l8 q (by omega)).2.2 : R (12*q-2) (12*q+6)))
  have n5 : R 2 (12*q+10) := tr n3 (cst (e5_1 (3*q-2) (by omega)) (by omega) (by omega) : R (18*q+13) (12*q+10))
  have n6 : R 2 (6*q+1) := tr n4 (hR.symm (cst (e4_1 (3*q-3) (by omega)) (by omega) (by omega) : R (6*q+1) (12*q-2)))
  have n7 : R 2 (12*q+8) := tr n5 (cst (st (12*q+10) (by unfold dom; omega)) rfl (l13 q (by omega)).2.1 : R (12*q+10) (12*q+8))
  have n8 : R 2 (12*q) := tr n6 (hR.symm (cst (e5_0 (3*q-3) (by omega)) (by omega) (by omega) : R (12*q) (6*q+1)))
  have n9 : R 2 (24*q+6) := tr n7 (cst (st (12*q+8) (by unfold dom; omega)) rfl (l8 q (by omega)).2.1 : R (12*q+8) (24*q+6))
  have n10 : R 2 (18*q+7) := tr n8 (hR.symm (cst (st (18*q+7) (by unfold dom; omega)) rfl (l10 q (by omega)).2.1 : R (18*q+7) (12*q)))
  have n11 : R 2 (12*q+5) := tr n9 (cst (e6_0 (1) (by omega)) (by omega) (by omega) : R (24*q+6) (12*q+5))
  have n12 : R 2 (18*q+11) := tr n10 (hR.symm (cst (st (18*q+11) (by unfold dom; omega)) rfl (l15 q (by omega)).1 : R (18*q+11) (18*q+7)))
  have n13 : R 2 (24*q+8) := tr n11 (cst (e7_1 (0) (by omega)) (by omega) (by omega) : R (12*q+5) (24*q+8))
  have n14 : R 2 (24*q+11) := tr n12 (hR.symm (cst (st (24*q+11) (by unfold dom; omega)) rfl (l14 q (by omega)).1 : R (24*q+11) (18*q+11)))
  have n15 : R 2 (12*q+12) := tr n13 (cst (st (24*q+8) (by unfold dom; omega)) rfl (l9 q (by omega)).2.2 : R (24*q+8) (12*q+12))
  have n16 : R 2 (24*q+4) := tr n14 (hR.symm (cst (e4_0 (0) (by omega)) (by omega) (by omega) : R (24*q+4) (24*q+11)))
  have n17 : R 2 (18*q+15) := tr n15 (cst (e4_0 (3*q-2) (by omega)) (by omega) (by omega) : R (12*q+12) (18*q+15))
  have n18 : R 2 (12*q+20) := tr n16 (cst (G4_0 (3*q-4) (by omega)) (by omega) (by omega) : R (24*q+4) (12*q+20))
  have n19 : R 2 (12*q+3) := tr n16 (hR.symm (cst (e7_1 (1) (by omega)) (by omega) (by omega) : R (12*q+3) (24*q+4)))
  have n20 : R 2 (12*q+14) := tr n17 (cst (e5_1 (3*q-3) (by omega)) (by omega) (by omega) : R (18*q+15) (12*q+14))
  have n21 : R 2 (6*q+11) := tr n18 (hR.symm (cst (e7_1 (3*q-3) (by omega)) (by omega) (by omega) : R (6*q+11) (12*q+20)))
  have n22 : R 2 (18*q+19) := tr n18 (cst (e4_0 (3*q-4) (by omega)) (by omega) (by omega) : R (12*q+20) (18*q+19))
  have n23 : R 2 (24*q+2) := tr n19 (hR.symm (cst (e6_0 (2) (by omega)) (by omega) (by omega) : R (24*q+2) (12*q+3)))
  have n24 : R 2 (6*q+7) := tr n20 (cst (st (12*q+14) (by unfold dom; omega)) rfl (l10 q (by omega)).1 : R (12*q+14) (6*q+7))
  have n25 : R 2 (24*q+14) := tr n21 (hR.symm (cst (st (24*q+14) (by unfold dom; omega)) rfl (l27 q (by omega)).2 : R (24*q+14) (6*q+11)))
  have n26 : R 2 (24*q+9) := tr n22 (hR.symm (cst (G5_1 (3*q-5) (by omega)) (by omega) (by omega) : R (24*q+9) (18*q+19)))
  have n27 : R 2 (24*q+18) := tr n24 (cst (st (6*q+7) (by unfold dom; omega)) rfl (l34 q (by omega)).1 : R (6*q+7) (24*q+18))
  have n28 : R 2 (18*q+9) := tr n25 (hR.symm (cst (st (18*q+9) (by unfold dom; omega)) rfl (l26 q (by omega)).1 : R (18*q+9) (24*q+14)))
  have n29 : R 2 (6*q+5) := tr n27 (cst (st (24*q+18) (by unfold dom; omega)) rfl (l35 q (by omega)).2 : R (24*q+18) (6*q+5))
  have n30 : R 2 (24*q+15) := tr n28 (hR.symm (cst (st (24*q+15) (by unfold dom; omega)) rfl (l29 q (by omega)).2 : R (24*q+15) (18*q+9)))
  have n31 : R 2 (24*q+10) := tr n29 (cst (st (6*q+5) (by unfold dom; omega)) rfl (l11 q (by omega)).2.1 : R (6*q+5) (24*q+10))
  have n32 : R 2 (3) := tr n30 (hR.symm (cst (st (3) (by unfold dom; omega)) rfl (l28 q (by omega)).1 : R (3) (24*q+15)))
  have n33 : R 2 (12*q+7) := tr n31 (cst (e6_0 (0) (by omega)) (by omega) (by omega) : R (24*q+10) (12*q+7))
  have n34 : R 2 (24*q+16) := tr n32 (hR.symm (cst (st (24*q+16) (by unfold dom; omega)) rfl (l31 q (by omega)).2 : R (24*q+16) (3)))
  have n35 : R 2 (24*q+12) := tr n33 (cst (st (12*q+7) (by unfold dom; omega)) rfl (l12 q (by omega)).2.1 : R (12*q+7) (24*q+12))
  have n36 : R 2 (5) := tr n34 (hR.symm (cst (st (5) (by unfold dom; omega)) rfl (l30 q (by omega)).1 : R (5) (24*q+16)))
  have n37 : R 2 (12*q+4) := tr n35 (cst (st (24*q+12) (by unfold dom; omega)) rfl (l13 q (by omega)).2.2 : R (24*q+12) (12*q+4))
  have n38 : R 2 (24*q+17) := tr n36 (hR.symm (cst (st (24*q+17) (by unfold dom; omega)) rfl (l33 q (by omega)).2 : R (24*q+17) (5)))
  have n39 : R 2 (6*q+3) := tr n37 (cst (e5_0 (3*q-2) (by omega)) (by omega) (by omega) : R (12*q+4) (6*q+3))
  have n40 : R 2 (6*q+9) := tr n38 (hR.symm (cst (st (6*q+9) (by unfold dom; omega)) rfl (l32 q (by omega)).1 : R (6*q+9) (24*q+17)))
  have n41 : R 2 (12*q+2) := tr n39 (cst (e4_1 (3*q-2) (by omega)) (by omega) (by omega) : R (6*q+3) (12*q+2))
  have n42 : R 2 (4) := tr n40 (hR.symm (cst (st (4) (by unfold dom; omega)) rfl (l11 q (by omega)).1 : R (4) (6*q+9)))
  have n43 : R 2 (12*q-4) := tr n41 (cst (st (12*q+2) (by unfold dom; omega)) rfl (l9 q (by omega)).2.1 : R (12*q+2) (12*q-4))
  have n44 : R 2 (12*q+11) := tr n42 (hR.symm (cst (e6_1 (0) (by omega)) (by omega) (by omega) : R (12*q+11) (4)))
  have n45 : R 2 (12) := tr n43 (hR.symm (cst (G5_0 (3*q-4) (by omega)) (by omega) (by omega) : R (12) (12*q-4)))
  have n46 : R 2 (6) := tr n44 (hR.symm (cst (e7_0 (0) (by omega)) (by omega) (by omega) : R (6) (12*q+11)))
  have n47 : R 2 (7) := tr n45 (cst (e5_0 (0) (by omega)) (by omega) (by omega) : R (12) (7))
  have n48 : R 2 (12*q+18) := tr n46 (hR.symm (cst (st (12*q+18) (by unfold dom; omega)) rfl (l9 q (by omega)).1 : R (12*q+18) (6)))
  have n49 : R 2 (10) := tr n47 (cst (e4_1 (0) (by omega)) (by omega) (by omega) : R (7) (10))
  have n50 : R 2 (18*q+17) := tr n48 (hR.symm (cst (e5_1 (3*q-4) (by omega)) (by omega) (by omega) : R (18*q+17) (12*q+18)))
  have n51 : R 2 (12*q+13) := tr n49 (cst (e7_0 (1) (by omega)) (by omega) (by omega) : R (10) (12*q+13))
  have n52 : R 2 (12*q+16) := tr n50 (hR.symm (cst (e4_0 (3*q-3) (by omega)) (by omega) (by omega) : R (12*q+16) (18*q+17)))
  have n53 : R 2 (8) := tr n51 (cst (e6_1 (1) (by omega)) (by omega) (by omega) : R (12*q+13) (8))
  have A4_0 : ∀ j, j < 3*q-1 → R 2 (24*q+4 - 4*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ 3*q-4) ∨ j = 3*q-3 ∨ j = 3*q-2 by omega) with e | e | e
    · exact tr n16 (cst (G4_0 (j-0) (by omega)) (by omega) (by omega))
    · exact cst n52 rfl (by omega)
    · exact cst n15 rfl (by omega)
  have A4_1 : ∀ j, j < 3*q-1 → R 2 (7 + 2*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ 3*q-4) ∨ j = 3*q-3 ∨ j = 3*q-2 by omega) with e | e | e
    · exact tr n47 (cst (G4_1 (j-0) (by omega)) (by omega) (by omega))
    · exact cst n6 rfl (by omega)
    · exact cst n39 rfl (by omega)
  have A5_0 : ∀ j, j < 3*q-1 → R 2 (12 + 4*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ 3*q-4) ∨ j = 3*q-3 ∨ j = 3*q-2 by omega) with e | e | e
    · exact tr n45 (cst (G5_0 (j-0) (by omega)) (by omega) (by omega))
    · exact cst n8 rfl (by omega)
    · exact cst n37 rfl (by omega)
  have A5_1 : ∀ j, j < 3*q-1 → R 2 (24*q+9 - 2*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ 3*q-5) ∨ j = 3*q-4 ∨ j = 3*q-3 ∨ j = 3*q-2 by omega) with e | e | e | e
    · exact tr n26 (cst (G5_1 (j-0) (by omega)) (by omega) (by omega))
    · exact cst n50 rfl (by omega)
    · exact cst n17 rfl (by omega)
    · exact cst n3 rfl (by omega)
  have A6_0 : ∀ j, j < 3*q-2 → R 2 (24*q+10 - 4*j) := by
    intro j hj
    rcases (show (2 ≤ j ∧ j ≤ 3*q-3) ∨ j = 0 ∨ j = 1 by omega) with e | e | e
    · exact tr n23 (cst (G6_0 (j-2) (by omega)) (by omega) (by omega))
    · exact cst n31 rfl (by omega)
    · exact cst n9 rfl (by omega)
  have A6_1 : ∀ j, j < 3*q-2 → R 2 (12*q+11 + 2*j) := by
    intro j hj
    rcases (show (1 ≤ j ∧ j ≤ 3*q-3) ∨ j = 0 by omega) with e | e
    · exact tr n51 (cst (G6_1 (j-1) (by omega)) (by omega) (by omega))
    · exact cst n44 rfl (by omega)
  have A7_0 : ∀ j, j < 3*q-2 → R 2 (6 + 4*j) := by
    intro j hj
    rcases (show (1 ≤ j ∧ j ≤ 3*q-3) ∨ j = 0 by omega) with e | e
    · exact tr n49 (cst (G7_0 (j-1) (by omega)) (by omega) (by omega))
    · exact cst n46 rfl (by omega)
  have A7_1 : ∀ j, j < 3*q-2 → R 2 (12*q+5 - 2*j) := by
    intro j hj
    rcases (show (1 ≤ j ∧ j ≤ 3*q-3) ∨ j = 0 by omega) with e | e
    · exact tr n19 (cst (G7_1 (j-1) (by omega)) (by omega) (by omega))
    · exact cst n11 rfl (by omega)
  exact cov0 q hq (fun y => R 2 y) A4_0 A4_1 A5_0 A5_1 A6_0 A6_1 A7_0 A7_1
    n53 n7 n4 n48 n41 n13 n20 n10 n42 n29 n0 n33 n2 n5 n35 n14 n12 n1 n28 n25 n32 n30 n36 n34 n40 n38 n24 n27

end CycNineteen.B
end

section
open Equiv
namespace CycNineteen.B

/-- Every dart of a ring vertex of parity 1 lies on a ladder or in the core. -/
lemma cov1 (q : ℕ) (hq : 7 ≤ q) (P : ℕ → Prop)
    (h0_0 : ∀ j, j < q-2 → P (6*q - 2*j))
    (h0_1 : ∀ j, j < q-2 → P (6 + 4*j))
    (h0_2 : ∀ j, j < q-2 → P (18*q+8 - 2*j))
    (h1_0 : ∀ j, j < q-2 → P (6*q+6 + 2*j))
    (h1_1 : ∀ j, j < q-2 → P (24*q+6 - 4*j))
    (h1_2 : ∀ j, j < q-2 → P (18*q+16 + 2*j))
    (h2_0 : ∀ j, j < q-2 → P (10*q+6 + 2*j))
    (h2_1 : ∀ j, j < q-2 → P (24*q+8 - 4*j))
    (h2_2 : ∀ j, j < q-2 → P (14*q+14 + 2*j))
    (h3_0 : ∀ j, j < q-2 → P (8 + 4*j))
    (h3_1 : ∀ j, j < q-2 → P (10*q - 2*j))
    (h3_2 : ∀ j, j < q-2 → P (14*q+6 - 2*j))
    (h4_2 : ∀ j, j < 3*q-1 → P (3 + 2*j))
    (h5_2 : ∀ j, j < 3*q-1 → P (24*q+7 - 2*j))
    (h6_2 : ∀ j, j < 3*q-2 → P (12*q+7 + 2*j))
    (h7_2 : ∀ j, j < 3*q-2 → P (12*q+3 - 2*j))
    (k10_2 : P (18*q+7)) (k11_2 : P (18*q+5)) (k12_2 : P (12*q+5)) (k14_1 : P (18*q+14)) (k14_2 : P (6*q+3)) (k15_1 : P (24*q+10)) (k15_2 : P (6*q+7)) (k16_1 : P (6*q+4)) (k16_2 : P (6*q+1)) (k17_0 : P (6*q+2)) (k17_1 : P (4*q+2)) (k17_2 : P (14*q+10)) (k18_0 : P (24*q+12)) (k18_1 : P (10*q+4)) (k18_2 : P (14*q+12)) (k19_0 : P (12*q+10)) (k19_1 : P (4*q)) (k19_2 : P (8*q+4)) (k20_0 : P (16*q+12)) (k20_1 : P (4*q-2)) (k20_2 : P (4*q+4)) (k21_0 : P (2)) (k21_1 : P (12*q+4)) (k21_2 : P (12*q+8)) (k22_0 : P (14*q+8)) (k22_1 : P (4)) (k22_2 : P (10*q+2)) (k23_0 : P (8*q+2)) (k23_1 : P (20*q+12)) (k23_2 : P (20*q+14)) (k24_0 : P (16*q+10)) (k24_1 : P (12*q+2)) (k24_2 : P (20*q+16)) (k25_0 : P (18*q+10)) (k25_1 : P (12*q+6)) (k25_2 : P (18*q+12)) (k26_1 : P (24*q+14)) (k27_0 : P (18*q+3)) (k28_1 : P (24*q+15)) (k29_0 : P (6*q+5)) (k30_1 : P (24*q+16)) (k31_0 : P (24*q+11)) (k32_1 : P (24*q+17)) (k33_0 : P (24*q+9)) (k34_1 : P (24*q+18)) (k35_0 : P (18*q+9))
    (x : ℕ) (hx : dom (24*q+14) x) : P x := by
  have cst : ∀ {a b : ℕ}, P a → a = b → P b := fun h e => e ▸ h
  rcases hx with ⟨hlo, hx⟩ | ⟨hlo, hx⟩
  · rcases (show (2 ≤ x ∧ x < 8) ∨ (8 ≤ x ∧ x < 4*q-5) ∨ (4*q-5 ≤ x ∧ x < 4*q+6) ∨ (4*q+6 ≤ x ∧ x < 6*q) ∨ (6*q ≤ x ∧ x < 6*q+9) ∨ (6*q+9 ≤ x ∧ x < 8*q+1) ∨ (8*q+1 ≤ x ∧ x < 8*q+6) ∨ (8*q+6 ≤ x ∧ x < 10*q+1) ∨ (10*q+1 ≤ x ∧ x < 10*q+6) ∨ (10*q+6 ≤ x ∧ x < 12*q+1) ∨ (12*q+1 ≤ x ∧ x < 12*q+12) ∨ (12*q+12 ≤ x ∧ x < 14*q+7) ∨ (14*q+7 ≤ x ∧ x < 14*q+14) ∨ (14*q+14 ≤ x ∧ x < 16*q+9) ∨ (16*q+9 ≤ x ∧ x < 16*q+14) ∨ (16*q+14 ≤ x ∧ x < 18*q+2) ∨ (18*q+2 ≤ x ∧ x < 18*q+16) ∨ (18*q+16 ≤ x ∧ x < 20*q+11) ∨ (20*q+11 ≤ x ∧ x < 20*q+20) ∨ (20*q+20 ≤ x ∧ x < 24*q+7) ∨ (24*q+7 ≤ x ∧ x < 24*q+13) by omega) with hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr
    · rcases (show x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 6 ∨ x = 7 by omega) with e | e | e | e | e | e
      · exact cst k21_0 (by omega)
      · exact cst (h4_2 (0) (by omega)) (by omega)
      · exact cst k22_1 (by omega)
      · exact cst (h4_2 (1) (by omega)) (by omega)
      · exact cst (h0_1 (0) (by omega)) (by omega)
      · exact cst (h4_2 (2) (by omega)) (by omega)
    · rcases (show x%4 = 0 ∨ x%4 = 1 ∨ x%4 = 2 ∨ x%4 = 3 by omega) with e | e | e | e
      · exact cst (h3_0 ((x-(8))/4) (by omega)) (by omega)
      · exact cst (h4_2 ((x-(3))/2) (by omega)) (by omega)
      · exact cst (h0_1 ((x-(6))/4) (by omega)) (by omega)
      · exact cst (h4_2 ((x-(3))/2) (by omega)) (by omega)
    · rcases (show x = 4*q-5 ∨ x = 4*q-4 ∨ x = 4*q-3 ∨ x = 4*q-2 ∨ x = 4*q-1 ∨ x = 4*q ∨ x = 4*q+1 ∨ x = 4*q+2 ∨ x = 4*q+3 ∨ x = 4*q+4 ∨ x = 4*q+5 by omega) with e | e | e | e | e | e | e | e | e | e | e
      · exact cst (h4_2 (2*q-4) (by omega)) (by omega)
      · exact cst (h3_0 (q-3) (by omega)) (by omega)
      · exact cst (h4_2 (2*q-3) (by omega)) (by omega)
      · exact cst k20_1 (by omega)
      · exact cst (h4_2 (2*q-2) (by omega)) (by omega)
      · exact cst k19_1 (by omega)
      · exact cst (h4_2 (2*q-1) (by omega)) (by omega)
      · exact cst k17_1 (by omega)
      · exact cst (h4_2 (2*q) (by omega)) (by omega)
      · exact cst k20_2 (by omega)
      · exact cst (h4_2 (2*q+1) (by omega)) (by omega)
    · rcases (show x%4 = 0 ∨ x%4 = 1 ∨ x%4 = 2 ∨ x%4 = 3 by omega) with e | e | e | e
      · exact cst (h0_0 (((6*q)-x)/2) (by omega)) (by omega)
      · exact cst (h4_2 ((x-(3))/2) (by omega)) (by omega)
      · exact cst (h0_0 (((6*q)-x)/2) (by omega)) (by omega)
      · exact cst (h4_2 ((x-(3))/2) (by omega)) (by omega)
    · rcases (show x = 6*q ∨ x = 6*q+1 ∨ x = 6*q+2 ∨ x = 6*q+3 ∨ x = 6*q+4 ∨ x = 6*q+5 ∨ x = 6*q+6 ∨ x = 6*q+7 ∨ x = 6*q+8 by omega) with e | e | e | e | e | e | e | e | e
      · exact cst (h0_0 (0) (by omega)) (by omega)
      · exact cst k16_2 (by omega)
      · exact cst k17_0 (by omega)
      · exact cst k14_2 (by omega)
      · exact cst k16_1 (by omega)
      · exact cst k29_0 (by omega)
      · exact cst (h1_0 (0) (by omega)) (by omega)
      · exact cst k15_2 (by omega)
      · exact cst (h1_0 (1) (by omega)) (by omega)
    · rcases (show x%4 = 0 ∨ x%4 = 1 ∨ x%4 = 2 ∨ x%4 = 3 by omega) with e | e | e | e
      · exact cst (h1_0 ((x-(6*q+6))/2) (by omega)) (by omega)
      · exact cst (h7_2 (((12*q+3)-x)/2) (by omega)) (by omega)
      · exact cst (h1_0 ((x-(6*q+6))/2) (by omega)) (by omega)
      · exact cst (h7_2 (((12*q+3)-x)/2) (by omega)) (by omega)
    · rcases (show x = 8*q+1 ∨ x = 8*q+2 ∨ x = 8*q+3 ∨ x = 8*q+4 ∨ x = 8*q+5 by omega) with e | e | e | e | e
      · exact cst (h7_2 (2*q+1) (by omega)) (by omega)
      · exact cst k23_0 (by omega)
      · exact cst (h7_2 (2*q) (by omega)) (by omega)
      · exact cst k19_2 (by omega)
      · exact cst (h7_2 (2*q-1) (by omega)) (by omega)
    · rcases (show x%4 = 0 ∨ x%4 = 1 ∨ x%4 = 2 ∨ x%4 = 3 by omega) with e | e | e | e
      · exact cst (h3_1 (((10*q)-x)/2) (by omega)) (by omega)
      · exact cst (h7_2 (((12*q+3)-x)/2) (by omega)) (by omega)
      · exact cst (h3_1 (((10*q)-x)/2) (by omega)) (by omega)
      · exact cst (h7_2 (((12*q+3)-x)/2) (by omega)) (by omega)
    · rcases (show x = 10*q+1 ∨ x = 10*q+2 ∨ x = 10*q+3 ∨ x = 10*q+4 ∨ x = 10*q+5 by omega) with e | e | e | e | e
      · exact cst (h7_2 (q+1) (by omega)) (by omega)
      · exact cst k22_2 (by omega)
      · exact cst (h7_2 (q) (by omega)) (by omega)
      · exact cst k18_1 (by omega)
      · exact cst (h7_2 (q-1) (by omega)) (by omega)
    · rcases (show x%4 = 0 ∨ x%4 = 1 ∨ x%4 = 2 ∨ x%4 = 3 by omega) with e | e | e | e
      · exact cst (h2_0 ((x-(10*q+6))/2) (by omega)) (by omega)
      · exact cst (h7_2 (((12*q+3)-x)/2) (by omega)) (by omega)
      · exact cst (h2_0 ((x-(10*q+6))/2) (by omega)) (by omega)
      · exact cst (h7_2 (((12*q+3)-x)/2) (by omega)) (by omega)
    · rcases (show x = 12*q+1 ∨ x = 12*q+2 ∨ x = 12*q+3 ∨ x = 12*q+4 ∨ x = 12*q+5 ∨ x = 12*q+6 ∨ x = 12*q+7 ∨ x = 12*q+8 ∨ x = 12*q+9 ∨ x = 12*q+10 ∨ x = 12*q+11 by omega) with e | e | e | e | e | e | e | e | e | e | e
      · exact cst (h7_2 (1) (by omega)) (by omega)
      · exact cst k24_1 (by omega)
      · exact cst (h7_2 (0) (by omega)) (by omega)
      · exact cst k21_1 (by omega)
      · exact cst k12_2 (by omega)
      · exact cst k25_1 (by omega)
      · exact cst (h6_2 (0) (by omega)) (by omega)
      · exact cst k21_2 (by omega)
      · exact cst (h6_2 (1) (by omega)) (by omega)
      · exact cst k19_0 (by omega)
      · exact cst (h6_2 (2) (by omega)) (by omega)
    · rcases (show x%4 = 0 ∨ x%4 = 1 ∨ x%4 = 2 ∨ x%4 = 3 by omega) with e | e | e | e
      · exact cst (h3_2 (((14*q+6)-x)/2) (by omega)) (by omega)
      · exact cst (h6_2 ((x-(12*q+7))/2) (by omega)) (by omega)
      · exact cst (h3_2 (((14*q+6)-x)/2) (by omega)) (by omega)
      · exact cst (h6_2 ((x-(12*q+7))/2) (by omega)) (by omega)
    · rcases (show x = 14*q+7 ∨ x = 14*q+8 ∨ x = 14*q+9 ∨ x = 14*q+10 ∨ x = 14*q+11 ∨ x = 14*q+12 ∨ x = 14*q+13 by omega) with e | e | e | e | e | e | e
      · exact cst (h6_2 (q) (by omega)) (by omega)
      · exact cst k22_0 (by omega)
      · exact cst (h6_2 (q+1) (by omega)) (by omega)
      · exact cst k17_2 (by omega)
      · exact cst (h6_2 (q+2) (by omega)) (by omega)
      · exact cst k18_2 (by omega)
      · exact cst (h6_2 (q+3) (by omega)) (by omega)
    · rcases (show x%4 = 0 ∨ x%4 = 1 ∨ x%4 = 2 ∨ x%4 = 3 by omega) with e | e | e | e
      · exact cst (h2_2 ((x-(14*q+14))/2) (by omega)) (by omega)
      · exact cst (h6_2 ((x-(12*q+7))/2) (by omega)) (by omega)
      · exact cst (h2_2 ((x-(14*q+14))/2) (by omega)) (by omega)
      · exact cst (h6_2 ((x-(12*q+7))/2) (by omega)) (by omega)
    · rcases (show x = 16*q+9 ∨ x = 16*q+10 ∨ x = 16*q+11 ∨ x = 16*q+12 ∨ x = 16*q+13 by omega) with e | e | e | e | e
      · exact cst (h6_2 (2*q+1) (by omega)) (by omega)
      · exact cst k24_0 (by omega)
      · exact cst (h6_2 (2*q+2) (by omega)) (by omega)
      · exact cst k20_0 (by omega)
      · exact cst (h6_2 (2*q+3) (by omega)) (by omega)
    · rcases (show x%4 = 0 ∨ x%4 = 1 ∨ x%4 = 2 ∨ x%4 = 3 by omega) with e | e | e | e
      · exact cst (h0_2 (((18*q+8)-x)/2) (by omega)) (by omega)
      · exact cst (h6_2 ((x-(12*q+7))/2) (by omega)) (by omega)
      · exact cst (h0_2 (((18*q+8)-x)/2) (by omega)) (by omega)
      · exact cst (h6_2 ((x-(12*q+7))/2) (by omega)) (by omega)
    · rcases (show x = 18*q+2 ∨ x = 18*q+3 ∨ x = 18*q+4 ∨ x = 18*q+5 ∨ x = 18*q+6 ∨ x = 18*q+7 ∨ x = 18*q+8 ∨ x = 18*q+9 ∨ x = 18*q+10 ∨ x = 18*q+11 ∨ x = 18*q+12 ∨ x = 18*q+13 ∨ x = 18*q+14 ∨ x = 18*q+15 by omega) with e | e | e | e | e | e | e | e | e | e | e | e | e | e
      · exact cst (h0_2 (3) (by omega)) (by omega)
      · exact cst k27_0 (by omega)
      · exact cst (h0_2 (2) (by omega)) (by omega)
      · exact cst k11_2 (by omega)
      · exact cst (h0_2 (1) (by omega)) (by omega)
      · exact cst k10_2 (by omega)
      · exact cst (h0_2 (0) (by omega)) (by omega)
      · exact cst k35_0 (by omega)
      · exact cst k25_0 (by omega)
      · exact cst (h5_2 (3*q-2) (by omega)) (by omega)
      · exact cst k25_2 (by omega)
      · exact cst (h5_2 (3*q-3) (by omega)) (by omega)
      · exact cst k14_1 (by omega)
      · exact cst (h5_2 (3*q-4) (by omega)) (by omega)
    · rcases (show x%4 = 0 ∨ x%4 = 1 ∨ x%4 = 2 ∨ x%4 = 3 by omega) with e | e | e | e
      · exact cst (h1_2 ((x-(18*q+16))/2) (by omega)) (by omega)
      · exact cst (h5_2 (((24*q+7)-x)/2) (by omega)) (by omega)
      · exact cst (h1_2 ((x-(18*q+16))/2) (by omega)) (by omega)
      · exact cst (h5_2 (((24*q+7)-x)/2) (by omega)) (by omega)
    · rcases (show x = 20*q+11 ∨ x = 20*q+12 ∨ x = 20*q+13 ∨ x = 20*q+14 ∨ x = 20*q+15 ∨ x = 20*q+16 ∨ x = 20*q+17 ∨ x = 20*q+18 ∨ x = 20*q+19 by omega) with e | e | e | e | e | e | e | e | e
      · exact cst (h5_2 (2*q-2) (by omega)) (by omega)
      · exact cst k23_1 (by omega)
      · exact cst (h5_2 (2*q-3) (by omega)) (by omega)
      · exact cst k23_2 (by omega)
      · exact cst (h5_2 (2*q-4) (by omega)) (by omega)
      · exact cst k24_2 (by omega)
      · exact cst (h5_2 (2*q-5) (by omega)) (by omega)
      · exact cst (h1_1 (q-3) (by omega)) (by omega)
      · exact cst (h5_2 (2*q-6) (by omega)) (by omega)
    · rcases (show x%4 = 0 ∨ x%4 = 1 ∨ x%4 = 2 ∨ x%4 = 3 by omega) with e | e | e | e
      · exact cst (h2_1 (((24*q+8)-x)/4) (by omega)) (by omega)
      · exact cst (h5_2 (((24*q+7)-x)/2) (by omega)) (by omega)
      · exact cst (h1_1 (((24*q+6)-x)/4) (by omega)) (by omega)
      · exact cst (h5_2 (((24*q+7)-x)/2) (by omega)) (by omega)
    · rcases (show x = 24*q+7 ∨ x = 24*q+8 ∨ x = 24*q+9 ∨ x = 24*q+10 ∨ x = 24*q+11 ∨ x = 24*q+12 by omega) with e | e | e | e | e | e
      · exact cst (h5_2 (0) (by omega)) (by omega)
      · exact cst (h2_1 (0) (by omega)) (by omega)
      · exact cst k33_0 (by omega)
      · exact cst k15_1 (by omega)
      · exact cst k31_0 (by omega)
      · exact cst k18_0 (by omega)
  · rcases (show x = 24*q+14 ∨ x = 24*q+15 ∨ x = 24*q+16 ∨ x = 24*q+17 ∨ x = 24*q+18 by omega) with e | e | e | e | e
    · exact cst k26_1 (by omega)
    · exact cst k28_1 (by omega)
    · exact cst k30_1 (by omega)
    · exact cst k32_1 (by omega)
    · exact cst k34_1 (by omega)

lemma facts1 (q : ℕ) (hq : 7 ≤ q) (x : ℕ) (hx : dom (24*q+14) x) : FF (24*q+14) (ph q) (D q) 1 x :=
  cov1 q hq (fun x => FF (24*q+14) (ph q) (D q) 1 x)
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
    (f10 q (by omega)).2.2
    (f11 q (by omega)).2.2
    (f12 q (by omega)).2.2
    (f14 q (by omega)).2.1
    (f14 q (by omega)).2.2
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
    (f21 q (by omega)).1
    (f21 q (by omega)).2.1
    (f21 q (by omega)).2.2
    (f22 q (by omega)).1
    (f22 q (by omega)).2.1
    (f22 q (by omega)).2.2
    (f23 q (by omega)).1
    (f23 q (by omega)).2.1
    (f23 q (by omega)).2.2
    (f24 q (by omega)).1
    (f24 q (by omega)).2.1
    (f24 q (by omega)).2.2
    (f25 q (by omega)).1
    (f25 q (by omega)).2.1
    (f25 q (by omega)).2.2
    (f26 q (by omega)).2
    (f27 q (by omega)).1
    (f28 q (by omega)).2
    (f29 q (by omega)).1
    (f30 q (by omega)).2
    (f31 q (by omega)).1
    (f32 q (by omega)).2
    (f33 q (by omega)).1
    (f34 q (by omega)).2
    (f35 q (by omega)).1
    x hx

end CycNineteen.B
end

section
open Equiv
namespace CycNineteen.B

set_option maxHeartbeats 4000000 in
theorem conn1 (q : ℕ) (hq : 7 ≤ q) (R : ℕ → ℕ → Prop) (hR : Equivalence R)
    (st : ∀ x, dom (24*q+14) x → R x (ph q 1 x)) :
    ∀ y, dom (24*q+14) y → R 2 y := by
  have cst : ∀ {a b a' b' : ℕ}, R a b → a = a' → b = b' → R a' b' := fun h e1 e2 => e1 ▸ e2 ▸ h
  have tr : ∀ {a b c : ℕ}, R a b → R b c → R a c := fun h1 h2 => hR.trans h1 h2
  have e0_0 : ∀ j, j < q-2 → R (6*q - 2*j) (6*q+6 + 2*j) := by
    intro j hj
    exact cst (st (6*q - 2*j) (by unfold dom; omega)) rfl (l0 q (by omega) j hj).1
  have e0_1 : ∀ j, j < q-2 → R (6 + 4*j) (18*q+14 + 2*j) := by
    intro j hj
    exact cst (st (6 + 4*j) (by unfold dom; omega)) rfl (l0 q (by omega) j hj).2.1
  have e0_2 : ∀ j, j < q-2 → R (18*q+8 - 2*j) (24*q+8 - 4*j) := by
    intro j hj
    exact cst (st (18*q+8 - 2*j) (by unfold dom; omega)) rfl (l0 q (by omega) j hj).2.2
  have e1_0 : ∀ j, j < q-2 → R (6*q+6 + 2*j) (6*q-2 - 2*j) := by
    intro j hj
    exact cst (st (6*q+6 + 2*j) (by unfold dom; omega)) rfl (l1 q (by omega) j hj).1
  have e1_1 : ∀ j, j < q-2 → R (24*q+6 - 4*j) (18*q+8 - 2*j) := by
    intro j hj
    exact cst (st (24*q+6 - 4*j) (by unfold dom; omega)) rfl (l1 q (by omega) j hj).2.1
  have e1_2 : ∀ j, j < q-2 → R (18*q+16 + 2*j) (8 + 4*j) := by
    intro j hj
    exact cst (st (18*q+16 + 2*j) (by unfold dom; omega)) rfl (l1 q (by omega) j hj).2.2
  have e2_0 : ∀ j, j < q-2 → R (10*q+6 + 2*j) (10*q - 2*j) := by
    intro j hj
    exact cst (st (10*q+6 + 2*j) (by unfold dom; omega)) rfl (l2 q (by omega) j hj).1
  have e2_1 : ∀ j, j < q-2 → R (24*q+8 - 4*j) (14*q+8 - 2*j) := by
    intro j hj
    exact cst (st (24*q+8 - 4*j) (by unfold dom; omega)) rfl (l2 q (by omega) j hj).2.1
  have e2_2 : ∀ j, j < q-2 → R (14*q+14 + 2*j) (6 + 4*j) := by
    intro j hj
    exact cst (st (14*q+14 + 2*j) (by unfold dom; omega)) rfl (l2 q (by omega) j hj).2.2
  have e3_0 : ∀ j, j < q-2 → R (8 + 4*j) (10*q+8 + 2*j) := by
    intro j hj
    exact cst (st (8 + 4*j) (by unfold dom; omega)) rfl (l3 q (by omega) j hj).1
  have e3_1 : ∀ j, j < q-2 → R (10*q - 2*j) (24*q+6 - 4*j) := by
    intro j hj
    exact cst (st (10*q - 2*j) (by unfold dom; omega)) rfl (l3 q (by omega) j hj).2.1
  have e3_2 : ∀ j, j < q-2 → R (14*q+6 - 2*j) (14*q+14 + 2*j) := by
    intro j hj
    exact cst (st (14*q+6 - 2*j) (by unfold dom; omega)) rfl (l3 q (by omega) j hj).2.2
  have e4_2 : ∀ j, j < 3*q-1 → R (3 + 2*j) (24*q+7 - 2*j) := by
    intro j hj
    exact cst (st (3 + 2*j) (by unfold dom; omega)) rfl (l4 q (by omega) j hj).2.2
  have e5_2 : ∀ j, j < 3*q-1 → R (24*q+7 - 2*j) (5 + 2*j) := by
    intro j hj
    exact cst (st (24*q+7 - 2*j) (by unfold dom; omega)) rfl (l5 q (by omega) j hj).2.2
  have e6_2 : ∀ j, j < 3*q-2 → R (12*q+7 + 2*j) (12*q+3 - 2*j) := by
    intro j hj
    exact cst (st (12*q+7 + 2*j) (by unfold dom; omega)) rfl (l6 q (by omega) j hj).2.2
  have e7_2 : ∀ j, j < 3*q-2 → R (12*q+3 - 2*j) (12*q+9 + 2*j) := by
    intro j hj
    exact cst (st (12*q+3 - 2*j) (by unfold dom; omega)) rfl (l7 q (by omega) j hj).2.2
  have g0_0 : ∀ j, j + 0 < q-3 → R (6*q - 2*(j+0)) (6*q - 2*(j+1)) := by
    intro j hj
    have w0 : R (6*q - 2*(j+0)) (6*q+6 + 2*(j+0)) := cst (e0_0 (j+0) (by omega)) (by omega) (by omega)
    have w1 : R (6*q+6 + 2*(j+0)) (6*q-2 - 2*(j+0)) := cst (e1_0 (j+0) (by omega)) (by omega) (by omega)
    exact cst (tr w0 w1) rfl (by omega)
  have G0_0 : ∀ j, j + 0 ≤ q-3 → R (6*q - 2*(0)) (6*q - 2*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g0_0 j (by omega)
      exact tr i (cst w (by omega) (by omega))
  have g0_1 : ∀ j, j + 1 < q-2 → R (6 + 4*(j+1)) (6 + 4*(j+0)) := by
    intro j hj
    have w0 : R (6 + 4*(j+1)) (18*q+14 + 2*(j+1)) := cst (e0_1 (j+1) (by omega)) (by omega) (by omega)
    have w1 : R (18*q+14 + 2*(j+1)) (8 + 4*(j+0)) := cst (e1_2 (j+0) (by omega)) (by omega) (by omega)
    have w2 : R (8 + 4*(j+0)) (10*q+8 + 2*(j+0)) := cst (e3_0 (j+0) (by omega)) (by omega) (by omega)
    have w3 : R (10*q+8 + 2*(j+0)) (10*q - 2*(j+1)) := cst (e2_0 (j+1) (by omega)) (by omega) (by omega)
    have w4 : R (10*q - 2*(j+1)) (24*q+6 - 4*(j+1)) := cst (e3_1 (j+1) (by omega)) (by omega) (by omega)
    have w5 : R (24*q+6 - 4*(j+1)) (18*q+8 - 2*(j+1)) := cst (e1_1 (j+1) (by omega)) (by omega) (by omega)
    have w6 : R (18*q+8 - 2*(j+1)) (24*q+8 - 4*(j+1)) := cst (e0_2 (j+1) (by omega)) (by omega) (by omega)
    have w7 : R (24*q+8 - 4*(j+1)) (14*q+8 - 2*(j+1)) := cst (e2_1 (j+1) (by omega)) (by omega) (by omega)
    have w8 : R (14*q+8 - 2*(j+1)) (14*q+14 + 2*(j+0)) := cst (e3_2 (j+0) (by omega)) (by omega) (by omega)
    have w9 : R (14*q+14 + 2*(j+0)) (6 + 4*(j+0)) := cst (e2_2 (j+0) (by omega)) (by omega) (by omega)
    exact cst (tr (tr (tr (tr (tr (tr (tr (tr (tr w0 w1) w2) w3) w4) w5) w6) w7) w8) w9) rfl (by omega)
  have G0_1 : ∀ j, j + 1 ≤ q-2 → R (6 + 4*(0)) (6 + 4*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g0_1 j (by omega)
      exact tr i (cst (hR.symm w) (by omega) (by omega))
  have g0_2 : ∀ j, j + 2 < q-2 → R (18*q+8 - 2*(j+2)) (18*q+8 - 2*(j+1)) := by
    intro j hj
    have w0 : R (18*q+8 - 2*(j+2)) (24*q+8 - 4*(j+2)) := cst (e0_2 (j+2) (by omega)) (by omega) (by omega)
    have w1 : R (24*q+8 - 4*(j+2)) (14*q+8 - 2*(j+2)) := cst (e2_1 (j+2) (by omega)) (by omega) (by omega)
    have w2 : R (14*q+8 - 2*(j+2)) (14*q+14 + 2*(j+1)) := cst (e3_2 (j+1) (by omega)) (by omega) (by omega)
    have w3 : R (14*q+14 + 2*(j+1)) (6 + 4*(j+1)) := cst (e2_2 (j+1) (by omega)) (by omega) (by omega)
    have w4 : R (6 + 4*(j+1)) (18*q+14 + 2*(j+1)) := cst (e0_1 (j+1) (by omega)) (by omega) (by omega)
    have w5 : R (18*q+14 + 2*(j+1)) (8 + 4*(j+0)) := cst (e1_2 (j+0) (by omega)) (by omega) (by omega)
    have w6 : R (8 + 4*(j+0)) (10*q+8 + 2*(j+0)) := cst (e3_0 (j+0) (by omega)) (by omega) (by omega)
    have w7 : R (10*q+8 + 2*(j+0)) (10*q - 2*(j+1)) := cst (e2_0 (j+1) (by omega)) (by omega) (by omega)
    have w8 : R (10*q - 2*(j+1)) (24*q+6 - 4*(j+1)) := cst (e3_1 (j+1) (by omega)) (by omega) (by omega)
    have w9 : R (24*q+6 - 4*(j+1)) (18*q+8 - 2*(j+1)) := cst (e1_1 (j+1) (by omega)) (by omega) (by omega)
    exact cst (tr (tr (tr (tr (tr (tr (tr (tr (tr w0 w1) w2) w3) w4) w5) w6) w7) w8) w9) rfl (by omega)
  have G0_2 : ∀ j, j + 2 ≤ q-2 → R (18*q+8 - 2*(1)) (18*q+8 - 2*(j+1)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g0_2 j (by omega)
      exact tr i (cst (hR.symm w) (by omega) (by omega))
  have g1_0 : ∀ j, j + 0 < q-3 → R (6*q+6 + 2*(j+0)) (6*q+6 + 2*(j+1)) := by
    intro j hj
    have w0 : R (6*q+6 + 2*(j+0)) (6*q-2 - 2*(j+0)) := cst (e1_0 (j+0) (by omega)) (by omega) (by omega)
    have w1 : R (6*q-2 - 2*(j+0)) (6*q+6 + 2*(j+1)) := cst (e0_0 (j+1) (by omega)) (by omega) (by omega)
    exact cst (tr w0 w1) rfl (by omega)
  have G1_0 : ∀ j, j + 0 ≤ q-3 → R (6*q+6 + 2*(0)) (6*q+6 + 2*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g1_0 j (by omega)
      exact tr i (cst w (by omega) (by omega))
  have g1_1 : ∀ j, j + 2 < q-2 → R (24*q+6 - 4*(j+2)) (24*q+6 - 4*(j+1)) := by
    intro j hj
    have w0 : R (24*q+6 - 4*(j+2)) (18*q+8 - 2*(j+2)) := cst (e1_1 (j+2) (by omega)) (by omega) (by omega)
    have w1 : R (18*q+8 - 2*(j+2)) (24*q+8 - 4*(j+2)) := cst (e0_2 (j+2) (by omega)) (by omega) (by omega)
    have w2 : R (24*q+8 - 4*(j+2)) (14*q+8 - 2*(j+2)) := cst (e2_1 (j+2) (by omega)) (by omega) (by omega)
    have w3 : R (14*q+8 - 2*(j+2)) (14*q+14 + 2*(j+1)) := cst (e3_2 (j+1) (by omega)) (by omega) (by omega)
    have w4 : R (14*q+14 + 2*(j+1)) (6 + 4*(j+1)) := cst (e2_2 (j+1) (by omega)) (by omega) (by omega)
    have w5 : R (6 + 4*(j+1)) (18*q+14 + 2*(j+1)) := cst (e0_1 (j+1) (by omega)) (by omega) (by omega)
    have w6 : R (18*q+14 + 2*(j+1)) (8 + 4*(j+0)) := cst (e1_2 (j+0) (by omega)) (by omega) (by omega)
    have w7 : R (8 + 4*(j+0)) (10*q+8 + 2*(j+0)) := cst (e3_0 (j+0) (by omega)) (by omega) (by omega)
    have w8 : R (10*q+8 + 2*(j+0)) (10*q - 2*(j+1)) := cst (e2_0 (j+1) (by omega)) (by omega) (by omega)
    have w9 : R (10*q - 2*(j+1)) (24*q+6 - 4*(j+1)) := cst (e3_1 (j+1) (by omega)) (by omega) (by omega)
    exact cst (tr (tr (tr (tr (tr (tr (tr (tr (tr w0 w1) w2) w3) w4) w5) w6) w7) w8) w9) rfl (by omega)
  have G1_1 : ∀ j, j + 2 ≤ q-2 → R (24*q+6 - 4*(1)) (24*q+6 - 4*(j+1)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g1_1 j (by omega)
      exact tr i (cst (hR.symm w) (by omega) (by omega))
  have g1_2 : ∀ j, j + 1 < q-3 → R (18*q+16 + 2*(j+1)) (18*q+16 + 2*(j+0)) := by
    intro j hj
    have w0 : R (18*q+16 + 2*(j+1)) (8 + 4*(j+1)) := cst (e1_2 (j+1) (by omega)) (by omega) (by omega)
    have w1 : R (8 + 4*(j+1)) (10*q+8 + 2*(j+1)) := cst (e3_0 (j+1) (by omega)) (by omega) (by omega)
    have w2 : R (10*q+8 + 2*(j+1)) (10*q - 2*(j+2)) := cst (e2_0 (j+2) (by omega)) (by omega) (by omega)
    have w3 : R (10*q - 2*(j+2)) (24*q+6 - 4*(j+2)) := cst (e3_1 (j+2) (by omega)) (by omega) (by omega)
    have w4 : R (24*q+6 - 4*(j+2)) (18*q+8 - 2*(j+2)) := cst (e1_1 (j+2) (by omega)) (by omega) (by omega)
    have w5 : R (18*q+8 - 2*(j+2)) (24*q+8 - 4*(j+2)) := cst (e0_2 (j+2) (by omega)) (by omega) (by omega)
    have w6 : R (24*q+8 - 4*(j+2)) (14*q+8 - 2*(j+2)) := cst (e2_1 (j+2) (by omega)) (by omega) (by omega)
    have w7 : R (14*q+8 - 2*(j+2)) (14*q+14 + 2*(j+1)) := cst (e3_2 (j+1) (by omega)) (by omega) (by omega)
    have w8 : R (14*q+14 + 2*(j+1)) (6 + 4*(j+1)) := cst (e2_2 (j+1) (by omega)) (by omega) (by omega)
    have w9 : R (6 + 4*(j+1)) (18*q+14 + 2*(j+1)) := cst (e0_1 (j+1) (by omega)) (by omega) (by omega)
    exact cst (tr (tr (tr (tr (tr (tr (tr (tr (tr w0 w1) w2) w3) w4) w5) w6) w7) w8) w9) rfl (by omega)
  have G1_2 : ∀ j, j + 1 ≤ q-3 → R (18*q+16 + 2*(0)) (18*q+16 + 2*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g1_2 j (by omega)
      exact tr i (cst (hR.symm w) (by omega) (by omega))
  have g2_0 : ∀ j, j + 2 < q-2 → R (10*q+6 + 2*(j+2)) (10*q+6 + 2*(j+1)) := by
    intro j hj
    have w0 : R (10*q+6 + 2*(j+2)) (10*q - 2*(j+2)) := cst (e2_0 (j+2) (by omega)) (by omega) (by omega)
    have w1 : R (10*q - 2*(j+2)) (24*q+6 - 4*(j+2)) := cst (e3_1 (j+2) (by omega)) (by omega) (by omega)
    have w2 : R (24*q+6 - 4*(j+2)) (18*q+8 - 2*(j+2)) := cst (e1_1 (j+2) (by omega)) (by omega) (by omega)
    have w3 : R (18*q+8 - 2*(j+2)) (24*q+8 - 4*(j+2)) := cst (e0_2 (j+2) (by omega)) (by omega) (by omega)
    have w4 : R (24*q+8 - 4*(j+2)) (14*q+8 - 2*(j+2)) := cst (e2_1 (j+2) (by omega)) (by omega) (by omega)
    have w5 : R (14*q+8 - 2*(j+2)) (14*q+14 + 2*(j+1)) := cst (e3_2 (j+1) (by omega)) (by omega) (by omega)
    have w6 : R (14*q+14 + 2*(j+1)) (6 + 4*(j+1)) := cst (e2_2 (j+1) (by omega)) (by omega) (by omega)
    have w7 : R (6 + 4*(j+1)) (18*q+14 + 2*(j+1)) := cst (e0_1 (j+1) (by omega)) (by omega) (by omega)
    have w8 : R (18*q+14 + 2*(j+1)) (8 + 4*(j+0)) := cst (e1_2 (j+0) (by omega)) (by omega) (by omega)
    have w9 : R (8 + 4*(j+0)) (10*q+8 + 2*(j+0)) := cst (e3_0 (j+0) (by omega)) (by omega) (by omega)
    exact cst (tr (tr (tr (tr (tr (tr (tr (tr (tr w0 w1) w2) w3) w4) w5) w6) w7) w8) w9) rfl (by omega)
  have G2_0 : ∀ j, j + 2 ≤ q-2 → R (10*q+6 + 2*(1)) (10*q+6 + 2*(j+1)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g2_0 j (by omega)
      exact tr i (cst (hR.symm w) (by omega) (by omega))
  have g2_1 : ∀ j, j + 2 < q-2 → R (24*q+8 - 4*(j+2)) (24*q+8 - 4*(j+1)) := by
    intro j hj
    have w0 : R (24*q+8 - 4*(j+2)) (14*q+8 - 2*(j+2)) := cst (e2_1 (j+2) (by omega)) (by omega) (by omega)
    have w1 : R (14*q+8 - 2*(j+2)) (14*q+14 + 2*(j+1)) := cst (e3_2 (j+1) (by omega)) (by omega) (by omega)
    have w2 : R (14*q+14 + 2*(j+1)) (6 + 4*(j+1)) := cst (e2_2 (j+1) (by omega)) (by omega) (by omega)
    have w3 : R (6 + 4*(j+1)) (18*q+14 + 2*(j+1)) := cst (e0_1 (j+1) (by omega)) (by omega) (by omega)
    have w4 : R (18*q+14 + 2*(j+1)) (8 + 4*(j+0)) := cst (e1_2 (j+0) (by omega)) (by omega) (by omega)
    have w5 : R (8 + 4*(j+0)) (10*q+8 + 2*(j+0)) := cst (e3_0 (j+0) (by omega)) (by omega) (by omega)
    have w6 : R (10*q+8 + 2*(j+0)) (10*q - 2*(j+1)) := cst (e2_0 (j+1) (by omega)) (by omega) (by omega)
    have w7 : R (10*q - 2*(j+1)) (24*q+6 - 4*(j+1)) := cst (e3_1 (j+1) (by omega)) (by omega) (by omega)
    have w8 : R (24*q+6 - 4*(j+1)) (18*q+8 - 2*(j+1)) := cst (e1_1 (j+1) (by omega)) (by omega) (by omega)
    have w9 : R (18*q+8 - 2*(j+1)) (24*q+8 - 4*(j+1)) := cst (e0_2 (j+1) (by omega)) (by omega) (by omega)
    exact cst (tr (tr (tr (tr (tr (tr (tr (tr (tr w0 w1) w2) w3) w4) w5) w6) w7) w8) w9) rfl (by omega)
  have G2_1 : ∀ j, j + 2 ≤ q-2 → R (24*q+8 - 4*(1)) (24*q+8 - 4*(j+1)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g2_1 j (by omega)
      exact tr i (cst (hR.symm w) (by omega) (by omega))
  have g2_2 : ∀ j, j + 1 < q-2 → R (14*q+14 + 2*(j+1)) (14*q+14 + 2*(j+0)) := by
    intro j hj
    have w0 : R (14*q+14 + 2*(j+1)) (6 + 4*(j+1)) := cst (e2_2 (j+1) (by omega)) (by omega) (by omega)
    have w1 : R (6 + 4*(j+1)) (18*q+14 + 2*(j+1)) := cst (e0_1 (j+1) (by omega)) (by omega) (by omega)
    have w2 : R (18*q+14 + 2*(j+1)) (8 + 4*(j+0)) := cst (e1_2 (j+0) (by omega)) (by omega) (by omega)
    have w3 : R (8 + 4*(j+0)) (10*q+8 + 2*(j+0)) := cst (e3_0 (j+0) (by omega)) (by omega) (by omega)
    have w4 : R (10*q+8 + 2*(j+0)) (10*q - 2*(j+1)) := cst (e2_0 (j+1) (by omega)) (by omega) (by omega)
    have w5 : R (10*q - 2*(j+1)) (24*q+6 - 4*(j+1)) := cst (e3_1 (j+1) (by omega)) (by omega) (by omega)
    have w6 : R (24*q+6 - 4*(j+1)) (18*q+8 - 2*(j+1)) := cst (e1_1 (j+1) (by omega)) (by omega) (by omega)
    have w7 : R (18*q+8 - 2*(j+1)) (24*q+8 - 4*(j+1)) := cst (e0_2 (j+1) (by omega)) (by omega) (by omega)
    have w8 : R (24*q+8 - 4*(j+1)) (14*q+8 - 2*(j+1)) := cst (e2_1 (j+1) (by omega)) (by omega) (by omega)
    have w9 : R (14*q+8 - 2*(j+1)) (14*q+14 + 2*(j+0)) := cst (e3_2 (j+0) (by omega)) (by omega) (by omega)
    exact cst (tr (tr (tr (tr (tr (tr (tr (tr (tr w0 w1) w2) w3) w4) w5) w6) w7) w8) w9) rfl (by omega)
  have G2_2 : ∀ j, j + 1 ≤ q-2 → R (14*q+14 + 2*(0)) (14*q+14 + 2*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g2_2 j (by omega)
      exact tr i (cst (hR.symm w) (by omega) (by omega))
  have g3_0 : ∀ j, j + 1 < q-3 → R (8 + 4*(j+1)) (8 + 4*(j+0)) := by
    intro j hj
    have w0 : R (8 + 4*(j+1)) (10*q+8 + 2*(j+1)) := cst (e3_0 (j+1) (by omega)) (by omega) (by omega)
    have w1 : R (10*q+8 + 2*(j+1)) (10*q - 2*(j+2)) := cst (e2_0 (j+2) (by omega)) (by omega) (by omega)
    have w2 : R (10*q - 2*(j+2)) (24*q+6 - 4*(j+2)) := cst (e3_1 (j+2) (by omega)) (by omega) (by omega)
    have w3 : R (24*q+6 - 4*(j+2)) (18*q+8 - 2*(j+2)) := cst (e1_1 (j+2) (by omega)) (by omega) (by omega)
    have w4 : R (18*q+8 - 2*(j+2)) (24*q+8 - 4*(j+2)) := cst (e0_2 (j+2) (by omega)) (by omega) (by omega)
    have w5 : R (24*q+8 - 4*(j+2)) (14*q+8 - 2*(j+2)) := cst (e2_1 (j+2) (by omega)) (by omega) (by omega)
    have w6 : R (14*q+8 - 2*(j+2)) (14*q+14 + 2*(j+1)) := cst (e3_2 (j+1) (by omega)) (by omega) (by omega)
    have w7 : R (14*q+14 + 2*(j+1)) (6 + 4*(j+1)) := cst (e2_2 (j+1) (by omega)) (by omega) (by omega)
    have w8 : R (6 + 4*(j+1)) (18*q+14 + 2*(j+1)) := cst (e0_1 (j+1) (by omega)) (by omega) (by omega)
    have w9 : R (18*q+14 + 2*(j+1)) (8 + 4*(j+0)) := cst (e1_2 (j+0) (by omega)) (by omega) (by omega)
    exact cst (tr (tr (tr (tr (tr (tr (tr (tr (tr w0 w1) w2) w3) w4) w5) w6) w7) w8) w9) rfl (by omega)
  have G3_0 : ∀ j, j + 1 ≤ q-3 → R (8 + 4*(0)) (8 + 4*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g3_0 j (by omega)
      exact tr i (cst (hR.symm w) (by omega) (by omega))
  have g3_1 : ∀ j, j + 2 < q-2 → R (10*q - 2*(j+2)) (10*q - 2*(j+1)) := by
    intro j hj
    have w0 : R (10*q - 2*(j+2)) (24*q+6 - 4*(j+2)) := cst (e3_1 (j+2) (by omega)) (by omega) (by omega)
    have w1 : R (24*q+6 - 4*(j+2)) (18*q+8 - 2*(j+2)) := cst (e1_1 (j+2) (by omega)) (by omega) (by omega)
    have w2 : R (18*q+8 - 2*(j+2)) (24*q+8 - 4*(j+2)) := cst (e0_2 (j+2) (by omega)) (by omega) (by omega)
    have w3 : R (24*q+8 - 4*(j+2)) (14*q+8 - 2*(j+2)) := cst (e2_1 (j+2) (by omega)) (by omega) (by omega)
    have w4 : R (14*q+8 - 2*(j+2)) (14*q+14 + 2*(j+1)) := cst (e3_2 (j+1) (by omega)) (by omega) (by omega)
    have w5 : R (14*q+14 + 2*(j+1)) (6 + 4*(j+1)) := cst (e2_2 (j+1) (by omega)) (by omega) (by omega)
    have w6 : R (6 + 4*(j+1)) (18*q+14 + 2*(j+1)) := cst (e0_1 (j+1) (by omega)) (by omega) (by omega)
    have w7 : R (18*q+14 + 2*(j+1)) (8 + 4*(j+0)) := cst (e1_2 (j+0) (by omega)) (by omega) (by omega)
    have w8 : R (8 + 4*(j+0)) (10*q+8 + 2*(j+0)) := cst (e3_0 (j+0) (by omega)) (by omega) (by omega)
    have w9 : R (10*q+8 + 2*(j+0)) (10*q - 2*(j+1)) := cst (e2_0 (j+1) (by omega)) (by omega) (by omega)
    exact cst (tr (tr (tr (tr (tr (tr (tr (tr (tr w0 w1) w2) w3) w4) w5) w6) w7) w8) w9) rfl (by omega)
  have G3_1 : ∀ j, j + 2 ≤ q-2 → R (10*q - 2*(1)) (10*q - 2*(j+1)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g3_1 j (by omega)
      exact tr i (cst (hR.symm w) (by omega) (by omega))
  have g3_2 : ∀ j, j + 1 < q-2 → R (14*q+6 - 2*(j+1)) (14*q+6 - 2*(j+0)) := by
    intro j hj
    have w0 : R (14*q+6 - 2*(j+1)) (14*q+14 + 2*(j+1)) := cst (e3_2 (j+1) (by omega)) (by omega) (by omega)
    have w1 : R (14*q+14 + 2*(j+1)) (6 + 4*(j+1)) := cst (e2_2 (j+1) (by omega)) (by omega) (by omega)
    have w2 : R (6 + 4*(j+1)) (18*q+14 + 2*(j+1)) := cst (e0_1 (j+1) (by omega)) (by omega) (by omega)
    have w3 : R (18*q+14 + 2*(j+1)) (8 + 4*(j+0)) := cst (e1_2 (j+0) (by omega)) (by omega) (by omega)
    have w4 : R (8 + 4*(j+0)) (10*q+8 + 2*(j+0)) := cst (e3_0 (j+0) (by omega)) (by omega) (by omega)
    have w5 : R (10*q+8 + 2*(j+0)) (10*q - 2*(j+1)) := cst (e2_0 (j+1) (by omega)) (by omega) (by omega)
    have w6 : R (10*q - 2*(j+1)) (24*q+6 - 4*(j+1)) := cst (e3_1 (j+1) (by omega)) (by omega) (by omega)
    have w7 : R (24*q+6 - 4*(j+1)) (18*q+8 - 2*(j+1)) := cst (e1_1 (j+1) (by omega)) (by omega) (by omega)
    have w8 : R (18*q+8 - 2*(j+1)) (24*q+8 - 4*(j+1)) := cst (e0_2 (j+1) (by omega)) (by omega) (by omega)
    have w9 : R (24*q+8 - 4*(j+1)) (14*q+8 - 2*(j+1)) := cst (e2_1 (j+1) (by omega)) (by omega) (by omega)
    exact cst (tr (tr (tr (tr (tr (tr (tr (tr (tr w0 w1) w2) w3) w4) w5) w6) w7) w8) w9) rfl (by omega)
  have G3_2 : ∀ j, j + 1 ≤ q-2 → R (14*q+6 - 2*(0)) (14*q+6 - 2*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g3_2 j (by omega)
      exact tr i (cst (hR.symm w) (by omega) (by omega))
  have g4_2 : ∀ j, j + 0 < 3*q-2 → R (3 + 2*(j+0)) (3 + 2*(j+1)) := by
    intro j hj
    have w0 : R (3 + 2*(j+0)) (24*q+7 - 2*(j+0)) := cst (e4_2 (j+0) (by omega)) (by omega) (by omega)
    have w1 : R (24*q+7 - 2*(j+0)) (5 + 2*(j+0)) := cst (e5_2 (j+0) (by omega)) (by omega) (by omega)
    exact cst (tr w0 w1) rfl (by omega)
  have G4_2 : ∀ j, j + 0 ≤ 3*q-2 → R (3 + 2*(0)) (3 + 2*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g4_2 j (by omega)
      exact tr i (cst w (by omega) (by omega))
  have g5_2 : ∀ j, j + 0 < 3*q-2 → R (24*q+7 - 2*(j+0)) (24*q+7 - 2*(j+1)) := by
    intro j hj
    have w0 : R (24*q+7 - 2*(j+0)) (5 + 2*(j+0)) := cst (e5_2 (j+0) (by omega)) (by omega) (by omega)
    have w1 : R (5 + 2*(j+0)) (24*q+7 - 2*(j+1)) := cst (e4_2 (j+1) (by omega)) (by omega) (by omega)
    exact cst (tr w0 w1) rfl (by omega)
  have G5_2 : ∀ j, j + 0 ≤ 3*q-2 → R (24*q+7 - 2*(0)) (24*q+7 - 2*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g5_2 j (by omega)
      exact tr i (cst w (by omega) (by omega))
  have g6_2 : ∀ j, j + 0 < 3*q-3 → R (12*q+7 + 2*(j+0)) (12*q+7 + 2*(j+1)) := by
    intro j hj
    have w0 : R (12*q+7 + 2*(j+0)) (12*q+3 - 2*(j+0)) := cst (e6_2 (j+0) (by omega)) (by omega) (by omega)
    have w1 : R (12*q+3 - 2*(j+0)) (12*q+9 + 2*(j+0)) := cst (e7_2 (j+0) (by omega)) (by omega) (by omega)
    exact cst (tr w0 w1) rfl (by omega)
  have G6_2 : ∀ j, j + 0 ≤ 3*q-3 → R (12*q+7 + 2*(0)) (12*q+7 + 2*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g6_2 j (by omega)
      exact tr i (cst w (by omega) (by omega))
  have g7_2 : ∀ j, j + 0 < 3*q-3 → R (12*q+3 - 2*(j+0)) (12*q+3 - 2*(j+1)) := by
    intro j hj
    have w0 : R (12*q+3 - 2*(j+0)) (12*q+9 + 2*(j+0)) := cst (e7_2 (j+0) (by omega)) (by omega) (by omega)
    have w1 : R (12*q+9 + 2*(j+0)) (12*q+3 - 2*(j+1)) := cst (e6_2 (j+1) (by omega)) (by omega) (by omega)
    exact cst (tr w0 w1) rfl (by omega)
  have G7_2 : ∀ j, j + 0 ≤ 3*q-3 → R (12*q+3 - 2*(0)) (12*q+3 - 2*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g7_2 j (by omega)
      exact tr i (cst w (by omega) (by omega))
  have n0 : R 2 (2) := hR.refl _
  have n1 : R 2 (12*q+6) := tr n0 (cst (st (2) (by unfold dom; omega)) rfl (l21 q (by omega)).1 : R (2) (12*q+6))
  have n2 : R 2 (10*q+4) := tr n0 (hR.symm (cst (st (10*q+4) (by unfold dom; omega)) rfl (l18 q (by omega)).2.1 : R (10*q+4) (2)))
  have n3 : R 2 (6*q+4) := tr n1 (cst (st (12*q+6) (by unfold dom; omega)) rfl (l25 q (by omega)).2.1 : R (12*q+6) (6*q+4))
  have n4 : R 2 (6*q+2) := tr n2 (hR.symm (cst (st (6*q+2) (by unfold dom; omega)) rfl (l17 q (by omega)).1 : R (6*q+2) (10*q+4)))
  have n5 : R 2 (12*q+5) := tr n3 (cst (st (6*q+4) (by unfold dom; omega)) rfl (l16 q (by omega)).2.1 : R (6*q+4) (12*q+5))
  have n6 : R 2 (18*q+10) := tr n4 (hR.symm (cst (st (18*q+10) (by unfold dom; omega)) rfl (l25 q (by omega)).1 : R (18*q+10) (6*q+2)))
  have n7 : R 2 (12*q+7) := tr n5 (cst (st (12*q+5) (by unfold dom; omega)) rfl (l12 q (by omega)).2.2 : R (12*q+5) (12*q+7))
  have n8 : R 2 (6*q+1) := tr n6 (hR.symm (cst (st (6*q+1) (by unfold dom; omega)) rfl (l16 q (by omega)).2.2 : R (6*q+1) (18*q+10)))
  have n9 : R 2 (18*q+1) := tr n7 (cst (G6_2 (3*q-3) (by omega)) (by omega) (by omega) : R (12*q+7) (18*q+1))
  have n10 : R 2 (12*q+3) := tr n7 (cst (e6_2 (0) (by omega)) (by omega) (by omega) : R (12*q+7) (12*q+3))
  have n11 : R 2 (18*q+11) := tr n8 (hR.symm (cst (e5_2 (3*q-2) (by omega)) (by omega) (by omega) : R (18*q+11) (6*q+1)))
  have n12 : R 2 (6*q+9) := tr n9 (cst (e6_2 (3*q-3) (by omega)) (by omega) (by omega) : R (18*q+1) (6*q+9))
  have n13 : R 2 (24*q+7) := tr n11 (hR.symm (cst (G5_2 (3*q-2) (by omega)) (by omega) (by omega) : R (24*q+7) (18*q+11)))
  have n14 : R 2 (18*q+3) := tr n12 (cst (e7_2 (3*q-3) (by omega)) (by omega) (by omega) : R (6*q+9) (18*q+3))
  have n15 : R 2 (3) := tr n13 (hR.symm (cst (e4_2 (0) (by omega)) (by omega) (by omega) : R (3) (24*q+7)))
  have n16 : R 2 (24*q+14) := tr n14 (cst (st (18*q+3) (by unfold dom; omega)) rfl (l27 q (by omega)).1 : R (18*q+3) (24*q+14))
  have n17 : R 2 (18*q+14) := tr n15 (hR.symm (cst (st (18*q+14) (by unfold dom; omega)) rfl (l14 q (by omega)).2.1 : R (18*q+14) (3)))
  have n18 : R 2 (6*q+5) := tr n16 (cst (st (24*q+14) (by unfold dom; omega)) rfl (l26 q (by omega)).2 : R (24*q+14) (6*q+5))
  have n19 : R 2 (6) := tr n17 (hR.symm (cst (e0_1 (0) (by omega)) (by omega) (by omega) : R (6) (18*q+14)))
  have n20 : R 2 (24*q+15) := tr n18 (cst (st (6*q+5) (by unfold dom; omega)) rfl (l29 q (by omega)).1 : R (6*q+5) (24*q+15))
  have n21 : R 2 (4*q-6) := tr n19 (cst (G0_1 (q-3) (by omega)) (by omega) (by omega) : R (6) (4*q-6))
  have n22 : R 2 (14*q+14) := tr n19 (hR.symm (cst (e2_2 (0) (by omega)) (by omega) (by omega) : R (14*q+14) (6)))
  have n23 : R 2 (24*q+11) := tr n20 (cst (st (24*q+15) (by unfold dom; omega)) rfl (l28 q (by omega)).2 : R (24*q+15) (24*q+11))
  have n24 : R 2 (20*q+8) := tr n21 (cst (e0_1 (q-3) (by omega)) (by omega) (by omega) : R (4*q-6) (20*q+8))
  have n25 : R 2 (16*q+8) := tr n21 (hR.symm (cst (e2_2 (q-3) (by omega)) (by omega) (by omega) : R (16*q+8) (4*q-6)))
  have n26 : R 2 (14*q+6) := tr n22 (hR.symm (cst (e3_2 (0) (by omega)) (by omega) (by omega) : R (14*q+6) (14*q+14)))
  have n27 : R 2 (24*q+16) := tr n23 (cst (st (24*q+11) (by unfold dom; omega)) rfl (l31 q (by omega)).1 : R (24*q+11) (24*q+16))
  have n28 : R 2 (18*q+16) := tr n24 (hR.symm (cst (G1_2 (q-4) (by omega)) (by omega) (by omega) : R (18*q+16) (20*q+8)))
  have n29 : R 2 (12*q+12) := tr n25 (hR.symm (cst (e3_2 (q-3) (by omega)) (by omega) (by omega) : R (12*q+12) (16*q+8)))
  have n30 : R 2 (24*q+4) := tr n26 (hR.symm (cst (e2_1 (1) (by omega)) (by omega) (by omega) : R (24*q+4) (14*q+6)))
  have n31 : R 2 (24*q+9) := tr n27 (cst (st (24*q+16) (by unfold dom; omega)) rfl (l30 q (by omega)).2 : R (24*q+16) (24*q+9))
  have n32 : R 2 (8) := tr n28 (cst (e1_2 (0) (by omega)) (by omega) (by omega) : R (18*q+16) (8))
  have n33 : R 2 (20*q+16) := tr n29 (hR.symm (cst (st (20*q+16) (by unfold dom; omega)) rfl (l24 q (by omega)).2.2 : R (20*q+16) (12*q+12)))
  have n34 : R 2 (18*q+6) := tr n30 (hR.symm (cst (e0_2 (1) (by omega)) (by omega) (by omega) : R (18*q+6) (24*q+4)))
  have n35 : R 2 (24*q+17) := tr n31 (cst (st (24*q+9) (by unfold dom; omega)) rfl (l33 q (by omega)).1 : R (24*q+9) (24*q+17))
  have n36 : R 2 (10*q+8) := tr n32 (cst (e3_0 (0) (by omega)) (by omega) (by omega) : R (8) (10*q+8))
  have n37 : R 2 (4*q+4) := tr n33 (hR.symm (cst (st (4*q+4) (by unfold dom; omega)) rfl (l20 q (by omega)).2.2 : R (4*q+4) (20*q+16)))
  have n38 : R 2 (24*q+2) := tr n34 (hR.symm (cst (e1_1 (1) (by omega)) (by omega) (by omega) : R (24*q+2) (18*q+6)))
  have n39 : R 2 (18*q+5) := tr n35 (cst (st (24*q+17) (by unfold dom; omega)) rfl (l32 q (by omega)).2 : R (24*q+17) (18*q+5))
  have n40 : R 2 (10*q-2) := tr n36 (cst (e2_0 (1) (by omega)) (by omega) (by omega) : R (10*q+8) (10*q-2))
  have n41 : R 2 (8*q) := tr n37 (hR.symm (cst (e1_0 (q-3) (by omega)) (by omega) (by omega) : R (8*q) (4*q+4)))
  have n42 : R 2 (18*q+9) := tr n39 (cst (st (18*q+5) (by unfold dom; omega)) rfl (l11 q (by omega)).2.2 : R (18*q+5) (18*q+9))
  have n43 : R 2 (6*q+6) := tr n41 (hR.symm (cst (G1_0 (q-3) (by omega)) (by omega) (by omega) : R (6*q+6) (8*q)))
  have n44 : R 2 (24*q+18) := tr n42 (cst (st (18*q+9) (by unfold dom; omega)) rfl (l35 q (by omega)).1 : R (18*q+9) (24*q+18))
  have n45 : R 2 (6*q) := tr n43 (hR.symm (cst (e0_0 (0) (by omega)) (by omega) (by omega) : R (6*q) (6*q+6)))
  have n46 : R 2 (18*q+7) := tr n44 (cst (st (24*q+18) (by unfold dom; omega)) rfl (l34 q (by omega)).2 : R (24*q+18) (18*q+7))
  have n47 : R 2 (6*q+3) := tr n45 (hR.symm (cst (st (6*q+3) (by unfold dom; omega)) rfl (l14 q (by omega)).2.2 : R (6*q+3) (6*q)))
  have n48 : R 2 (6*q+7) := tr n46 (cst (st (18*q+7) (by unfold dom; omega)) rfl (l10 q (by omega)).2.2 : R (18*q+7) (6*q+7))
  have n49 : R 2 (24*q+10) := tr n47 (hR.symm (cst (st (24*q+10) (by unfold dom; omega)) rfl (l15 q (by omega)).2.1 : R (24*q+10) (6*q+3)))
  have n50 : R 2 (4) := tr n48 (cst (st (6*q+7) (by unfold dom; omega)) rfl (l15 q (by omega)).2.2 : R (6*q+7) (4))
  have n51 : R 2 (10*q+2) := tr n49 (hR.symm (cst (st (10*q+2) (by unfold dom; omega)) rfl (l22 q (by omega)).2.2 : R (10*q+2) (24*q+10)))
  have n52 : R 2 (10*q+6) := tr n50 (cst (st (4) (by unfold dom; omega)) rfl (l22 q (by omega)).2.1 : R (4) (10*q+6))
  have n53 : R 2 (24*q+12) := tr n51 (hR.symm (cst (st (24*q+12) (by unfold dom; omega)) rfl (l18 q (by omega)).1 : R (24*q+12) (10*q+2)))
  have n54 : R 2 (10*q) := tr n52 (cst (e2_0 (0) (by omega)) (by omega) (by omega) : R (10*q+6) (10*q))
  have n55 : R 2 (12*q+4) := tr n53 (hR.symm (cst (st (12*q+4) (by unfold dom; omega)) rfl (l21 q (by omega)).2.1 : R (12*q+4) (24*q+12)))
  have n56 : R 2 (24*q+6) := tr n54 (cst (e3_1 (0) (by omega)) (by omega) (by omega) : R (10*q) (24*q+6))
  have n57 : R 2 (4*q) := tr n55 (hR.symm (cst (st (4*q) (by unfold dom; omega)) rfl (l19 q (by omega)).2.1 : R (4*q) (12*q+4)))
  have n58 : R 2 (18*q+8) := tr n56 (cst (e1_1 (0) (by omega)) (by omega) (by omega) : R (24*q+6) (18*q+8))
  have n59 : R 2 (8*q+2) := tr n57 (hR.symm (cst (st (8*q+2) (by unfold dom; omega)) rfl (l23 q (by omega)).1 : R (8*q+2) (4*q)))
  have n60 : R 2 (24*q+8) := tr n58 (cst (e0_2 (0) (by omega)) (by omega) (by omega) : R (18*q+8) (24*q+8))
  have n61 : R 2 (4*q-2) := tr n59 (hR.symm (cst (st (4*q-2) (by unfold dom; omega)) rfl (l20 q (by omega)).2.1 : R (4*q-2) (8*q+2)))
  have n62 : R 2 (14*q+8) := tr n60 (cst (e2_1 (0) (by omega)) (by omega) (by omega) : R (24*q+8) (14*q+8))
  have n63 : R 2 (16*q+10) := tr n61 (hR.symm (cst (st (16*q+10) (by unfold dom; omega)) rfl (l24 q (by omega)).1 : R (16*q+10) (4*q-2)))
  have n64 : R 2 (14*q+12) := tr n62 (cst (st (14*q+8) (by unfold dom; omega)) rfl (l22 q (by omega)).1 : R (14*q+8) (14*q+12))
  have n65 : R 2 (12*q+10) := tr n63 (hR.symm (cst (st (12*q+10) (by unfold dom; omega)) rfl (l19 q (by omega)).1 : R (12*q+10) (16*q+10)))
  have n66 : R 2 (14*q+10) := tr n64 (cst (st (14*q+12) (by unfold dom; omega)) rfl (l18 q (by omega)).2.2 : R (14*q+12) (14*q+10))
  have n67 : R 2 (12*q+8) := tr n65 (hR.symm (cst (st (12*q+8) (by unfold dom; omega)) rfl (l21 q (by omega)).2.2 : R (12*q+8) (12*q+10)))
  have n68 : R 2 (20*q+12) := tr n66 (cst (st (14*q+10) (by unfold dom; omega)) rfl (l17 q (by omega)).2.2 : R (14*q+10) (20*q+12))
  have n69 : R 2 (18*q+12) := tr n67 (hR.symm (cst (st (18*q+12) (by unfold dom; omega)) rfl (l25 q (by omega)).2.2 : R (18*q+12) (12*q+8)))
  have n70 : R 2 (16*q+12) := tr n68 (cst (st (20*q+12) (by unfold dom; omega)) rfl (l23 q (by omega)).2.1 : R (20*q+12) (16*q+12))
  have n71 : R 2 (4*q+2) := tr n69 (hR.symm (cst (st (4*q+2) (by unfold dom; omega)) rfl (l17 q (by omega)).2.1 : R (4*q+2) (18*q+12)))
  have n72 : R 2 (20*q+10) := tr n70 (cst (st (16*q+12) (by unfold dom; omega)) rfl (l20 q (by omega)).1 : R (16*q+12) (20*q+10))
  have n73 : R 2 (20*q+14) := tr n71 (hR.symm (cst (st (20*q+14) (by unfold dom; omega)) rfl (l23 q (by omega)).2.2 : R (20*q+14) (4*q+2)))
  have n74 : R 2 (4*q-4) := tr n72 (cst (e1_2 (q-3) (by omega)) (by omega) (by omega) : R (20*q+10) (4*q-4))
  have n75 : R 2 (8*q+4) := tr n73 (hR.symm (cst (st (8*q+4) (by unfold dom; omega)) rfl (l19 q (by omega)).2.2 : R (8*q+4) (20*q+14)))
  have n76 : R 2 (12*q+2) := tr n74 (cst (e3_0 (q-3) (by omega)) (by omega) (by omega) : R (4*q-4) (12*q+2))
  have A0_0 : ∀ j, j < q-2 → R 2 (6*q - 2*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ q-3) by omega) with e
    · exact tr n45 (cst (G0_0 (j-0) (by omega)) (by omega) (by omega))
  have A0_1 : ∀ j, j < q-2 → R 2 (6 + 4*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ q-3) by omega) with e
    · exact tr n19 (cst (G0_1 (j-0) (by omega)) (by omega) (by omega))
  have A0_2 : ∀ j, j < q-2 → R 2 (18*q+8 - 2*j) := by
    intro j hj
    rcases (show (1 ≤ j ∧ j ≤ q-3) ∨ j = 0 by omega) with e | e
    · exact tr n34 (cst (G0_2 (j-1) (by omega)) (by omega) (by omega))
    · exact cst n58 rfl (by omega)
  have A1_0 : ∀ j, j < q-2 → R 2 (6*q+6 + 2*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ q-3) by omega) with e
    · exact tr n43 (cst (G1_0 (j-0) (by omega)) (by omega) (by omega))
  have A1_1 : ∀ j, j < q-2 → R 2 (24*q+6 - 4*j) := by
    intro j hj
    rcases (show (1 ≤ j ∧ j ≤ q-3) ∨ j = 0 by omega) with e | e
    · exact tr n38 (cst (G1_1 (j-1) (by omega)) (by omega) (by omega))
    · exact cst n56 rfl (by omega)
  have A1_2 : ∀ j, j < q-2 → R 2 (18*q+16 + 2*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ q-4) ∨ j = q-3 by omega) with e | e
    · exact tr n28 (cst (G1_2 (j-0) (by omega)) (by omega) (by omega))
    · exact cst n72 rfl (by omega)
  have A2_0 : ∀ j, j < q-2 → R 2 (10*q+6 + 2*j) := by
    intro j hj
    rcases (show (1 ≤ j ∧ j ≤ q-3) ∨ j = 0 by omega) with e | e
    · exact tr n36 (cst (G2_0 (j-1) (by omega)) (by omega) (by omega))
    · exact cst n52 rfl (by omega)
  have A2_1 : ∀ j, j < q-2 → R 2 (24*q+8 - 4*j) := by
    intro j hj
    rcases (show (1 ≤ j ∧ j ≤ q-3) ∨ j = 0 by omega) with e | e
    · exact tr n30 (cst (G2_1 (j-1) (by omega)) (by omega) (by omega))
    · exact cst n60 rfl (by omega)
  have A2_2 : ∀ j, j < q-2 → R 2 (14*q+14 + 2*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ q-3) by omega) with e
    · exact tr n22 (cst (G2_2 (j-0) (by omega)) (by omega) (by omega))
  have A3_0 : ∀ j, j < q-2 → R 2 (8 + 4*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ q-4) ∨ j = q-3 by omega) with e | e
    · exact tr n32 (cst (G3_0 (j-0) (by omega)) (by omega) (by omega))
    · exact cst n74 rfl (by omega)
  have A3_1 : ∀ j, j < q-2 → R 2 (10*q - 2*j) := by
    intro j hj
    rcases (show (1 ≤ j ∧ j ≤ q-3) ∨ j = 0 by omega) with e | e
    · exact tr n40 (cst (G3_1 (j-1) (by omega)) (by omega) (by omega))
    · exact cst n54 rfl (by omega)
  have A3_2 : ∀ j, j < q-2 → R 2 (14*q+6 - 2*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ q-3) by omega) with e
    · exact tr n26 (cst (G3_2 (j-0) (by omega)) (by omega) (by omega))
  have A4_2 : ∀ j, j < 3*q-1 → R 2 (3 + 2*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ 3*q-2) by omega) with e
    · exact tr n15 (cst (G4_2 (j-0) (by omega)) (by omega) (by omega))
  have A5_2 : ∀ j, j < 3*q-1 → R 2 (24*q+7 - 2*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ 3*q-2) by omega) with e
    · exact tr n13 (cst (G5_2 (j-0) (by omega)) (by omega) (by omega))
  have A6_2 : ∀ j, j < 3*q-2 → R 2 (12*q+7 + 2*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ 3*q-3) by omega) with e
    · exact tr n7 (cst (G6_2 (j-0) (by omega)) (by omega) (by omega))
  have A7_2 : ∀ j, j < 3*q-2 → R 2 (12*q+3 - 2*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ 3*q-3) by omega) with e
    · exact tr n10 (cst (G7_2 (j-0) (by omega)) (by omega) (by omega))
  exact cov1 q hq (fun y => R 2 y) A0_0 A0_1 A0_2 A1_0 A1_1 A1_2 A2_0 A2_1 A2_2 A3_0 A3_1 A3_2 A4_2 A5_2 A6_2 A7_2
    n46 n39 n5 n17 n47 n49 n48 n3 n8 n4 n71 n66 n53 n2 n64 n65 n57 n75 n70 n61 n37 n0 n55 n67 n62 n50 n51 n59 n68 n73 n63 n76 n33 n6 n1 n69 n16 n14 n20 n18 n27 n23 n35 n31 n44 n42

end CycNineteen.B
end

section
open Equiv
namespace CycNineteen.B

lemma apx (q : ℕ) (hq : 7 ≤ q) : ∀ j < 5, ∀ p < 2, 2 ≤ D q j p ∧ D q j p + 2 ≤ 24*q+14 ∧ D q j p % 2 = 1 ∧
    ph q ((p + D q j p) % 2) (24*q+14 + j) = 24*q+14 - D q j p := by
  intro j hj p hp
  interval_cases j <;> interval_cases p
  · have e : D q 0 0 = 18*q+9 := by unfold D; simp
    rw [e, show (0 + (18*q+9)) % 2 = 1 by omega]
    refine ⟨by omega, by omega, by omega, ?_⟩
    exact (l26 q (by omega)).2.trans (by omega)
  · have e : D q 0 1 = 18*q+3 := by unfold D; simp
    rw [e, show (1 + (18*q+3)) % 2 = 0 by omega]
    refine ⟨by omega, by omega, by omega, ?_⟩
    exact (l27 q (by omega)).2.trans (by omega)
  · have e : D q 1 0 = 3 := by unfold D; simp
    rw [e, show (0 + (3)) % 2 = 1 by omega]
    refine ⟨by omega, by omega, by omega, ?_⟩
    exact (l28 q (by omega)).2.trans (by omega)
  · have e : D q 1 1 = 6*q+5 := by unfold D; simp
    rw [e, show (1 + (6*q+5)) % 2 = 0 by omega]
    refine ⟨by omega, by omega, by omega, ?_⟩
    exact (l29 q (by omega)).2.trans (by omega)
  · have e : D q 2 0 = 5 := by unfold D; simp
    rw [e, show (0 + (5)) % 2 = 1 by omega]
    refine ⟨by omega, by omega, by omega, ?_⟩
    exact (l30 q (by omega)).2.trans (by omega)
  · have e : D q 2 1 = 24*q+11 := by unfold D; simp
    rw [e, show (1 + (24*q+11)) % 2 = 0 by omega]
    refine ⟨by omega, by omega, by omega, ?_⟩
    exact (l31 q (by omega)).2.trans (by omega)
  · have e : D q 3 0 = 6*q+9 := by unfold D; simp
    rw [e, show (0 + (6*q+9)) % 2 = 1 by omega]
    refine ⟨by omega, by omega, by omega, ?_⟩
    exact (l32 q (by omega)).2.trans (by omega)
  · have e : D q 3 1 = 24*q+9 := by unfold D; simp
    rw [e, show (1 + (24*q+9)) % 2 = 0 by omega]
    refine ⟨by omega, by omega, by omega, ?_⟩
    exact (l33 q (by omega)).2.trans (by omega)
  · have e : D q 4 0 = 6*q+7 := by unfold D; simp
    rw [e, show (0 + (6*q+7)) % 2 = 1 by omega]
    refine ⟨by omega, by omega, by omega, ?_⟩
    exact (l34 q (by omega)).2.trans (by omega)
  · have e : D q 4 1 = 18*q+9 := by unfold D; simp
    rw [e, show (1 + (18*q+9)) % 2 = 0 by omega]
    refine ⟨by omega, by omega, by omega, ?_⟩
    exact (l35 q (by omega)).2.trans (by omega)

lemma sums (q : ℕ) (hq : 7 ≤ q) : ∀ j < 5, Nat.gcd (D q j 0 + D q j 1) (24*q+14) = 2 := by
  intro j hj
  interval_cases j
  · have e : D q 0 0 + D q 0 1 = 36*q+12 := by unfold D; simp; omega
    rw [e]; exact gcd_two 2 3 18 (by omega) (by omega) (by omega) (by omega)
  · have e : D q 1 0 + D q 1 1 = 6*q+8 := by unfold D; simp; omega
    rw [e]; exact gcd_two 4 1 18 (by omega) (by omega) (by omega) (by omega)
  · have e : D q 2 0 + D q 2 1 = 24*q+16 := by unfold D; simp; omega
    rw [e]; exact gcd_two 1 1 2 (by omega) (by omega) (by omega) (by omega)
  · have e : D q 3 0 + D q 3 1 = 30*q+18 := by unfold D; simp; omega
    rw [e]; exact gcd_two 4 5 2 (by omega) (by omega) (by omega) (by omega)
  · have e : D q 4 0 + D q 4 1 = 24*q+16 := by unfold D; simp; omega
    rw [e]; exact gcd_two 1 1 2 (by omega) (by omega) (by omega) (by omega)

theorem bas (q : ℕ) (hq : 7 ≤ q) : Bas (24*q+14) (ph q) (D q) where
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

end CycNineteen.B
end

section
open Equiv
namespace CycNineteen.B

set_option maxHeartbeats 4000000 in
theorem connH (q : ℕ) (hq : 7 ≤ q) (R : ℕ → ℕ → Prop) (hR : Equivalence R)
    (st : ∀ x, dom (24*q+14) x → x ≠ 24*q+17 → x ≠ 18*q+3 → x ≠ 18*q+9 → R x (ph q 1 x)) (a0 : R (24*q+17) (24*q+18)) (a1 : R (18*q+3) (18*q+5)) (a2 : R (18*q+9) (24*q+14)) :
    ∀ y, dom (24*q+14) y → R 2 y := by
  have cst : ∀ {a b a' b' : ℕ}, R a b → a = a' → b = b' → R a' b' := fun h e1 e2 => e1 ▸ e2 ▸ h
  have tr : ∀ {a b c : ℕ}, R a b → R b c → R a c := fun h1 h2 => hR.trans h1 h2
  have e0_0 : ∀ j, j < q-2 → R (6*q - 2*j) (6*q+6 + 2*j) := by
    intro j hj
    exact cst (st (6*q - 2*j) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l0 q (by omega) j hj).1
  have e0_1 : ∀ j, j < q-2 → R (6 + 4*j) (18*q+14 + 2*j) := by
    intro j hj
    exact cst (st (6 + 4*j) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l0 q (by omega) j hj).2.1
  have e0_2 : ∀ j, j < q-2 → R (18*q+8 - 2*j) (24*q+8 - 4*j) := by
    intro j hj
    exact cst (st (18*q+8 - 2*j) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l0 q (by omega) j hj).2.2
  have e1_0 : ∀ j, j < q-2 → R (6*q+6 + 2*j) (6*q-2 - 2*j) := by
    intro j hj
    exact cst (st (6*q+6 + 2*j) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l1 q (by omega) j hj).1
  have e1_1 : ∀ j, j < q-2 → R (24*q+6 - 4*j) (18*q+8 - 2*j) := by
    intro j hj
    exact cst (st (24*q+6 - 4*j) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l1 q (by omega) j hj).2.1
  have e1_2 : ∀ j, j < q-2 → R (18*q+16 + 2*j) (8 + 4*j) := by
    intro j hj
    exact cst (st (18*q+16 + 2*j) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l1 q (by omega) j hj).2.2
  have e2_0 : ∀ j, j < q-2 → R (10*q+6 + 2*j) (10*q - 2*j) := by
    intro j hj
    exact cst (st (10*q+6 + 2*j) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l2 q (by omega) j hj).1
  have e2_1 : ∀ j, j < q-2 → R (24*q+8 - 4*j) (14*q+8 - 2*j) := by
    intro j hj
    exact cst (st (24*q+8 - 4*j) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l2 q (by omega) j hj).2.1
  have e2_2 : ∀ j, j < q-2 → R (14*q+14 + 2*j) (6 + 4*j) := by
    intro j hj
    exact cst (st (14*q+14 + 2*j) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l2 q (by omega) j hj).2.2
  have e3_0 : ∀ j, j < q-2 → R (8 + 4*j) (10*q+8 + 2*j) := by
    intro j hj
    exact cst (st (8 + 4*j) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l3 q (by omega) j hj).1
  have e3_1 : ∀ j, j < q-2 → R (10*q - 2*j) (24*q+6 - 4*j) := by
    intro j hj
    exact cst (st (10*q - 2*j) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l3 q (by omega) j hj).2.1
  have e3_2 : ∀ j, j < q-2 → R (14*q+6 - 2*j) (14*q+14 + 2*j) := by
    intro j hj
    exact cst (st (14*q+6 - 2*j) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l3 q (by omega) j hj).2.2
  have e4_2 : ∀ j, j < 3*q-1 → R (3 + 2*j) (24*q+7 - 2*j) := by
    intro j hj
    exact cst (st (3 + 2*j) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l4 q (by omega) j hj).2.2
  have e5_2 : ∀ j, j < 3*q-1 → R (24*q+7 - 2*j) (5 + 2*j) := by
    intro j hj
    exact cst (st (24*q+7 - 2*j) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l5 q (by omega) j hj).2.2
  have e6_2 : ∀ j, j < 3*q-2 → R (12*q+7 + 2*j) (12*q+3 - 2*j) := by
    intro j hj
    exact cst (st (12*q+7 + 2*j) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l6 q (by omega) j hj).2.2
  have e7_2 : ∀ j, j < 3*q-2 → R (12*q+3 - 2*j) (12*q+9 + 2*j) := by
    intro j hj
    exact cst (st (12*q+3 - 2*j) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l7 q (by omega) j hj).2.2
  have g0_0 : ∀ j, j + 0 < q-3 → R (6*q - 2*(j+0)) (6*q - 2*(j+1)) := by
    intro j hj
    have w0 : R (6*q - 2*(j+0)) (6*q+6 + 2*(j+0)) := cst (e0_0 (j+0) (by omega)) (by omega) (by omega)
    have w1 : R (6*q+6 + 2*(j+0)) (6*q-2 - 2*(j+0)) := cst (e1_0 (j+0) (by omega)) (by omega) (by omega)
    exact cst (tr w0 w1) rfl (by omega)
  have G0_0 : ∀ j, j + 0 ≤ q-3 → R (6*q - 2*(0)) (6*q - 2*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g0_0 j (by omega)
      exact tr i (cst w (by omega) (by omega))
  have g0_1 : ∀ j, j + 1 < q-2 → R (6 + 4*(j+1)) (6 + 4*(j+0)) := by
    intro j hj
    have w0 : R (6 + 4*(j+1)) (18*q+14 + 2*(j+1)) := cst (e0_1 (j+1) (by omega)) (by omega) (by omega)
    have w1 : R (18*q+14 + 2*(j+1)) (8 + 4*(j+0)) := cst (e1_2 (j+0) (by omega)) (by omega) (by omega)
    have w2 : R (8 + 4*(j+0)) (10*q+8 + 2*(j+0)) := cst (e3_0 (j+0) (by omega)) (by omega) (by omega)
    have w3 : R (10*q+8 + 2*(j+0)) (10*q - 2*(j+1)) := cst (e2_0 (j+1) (by omega)) (by omega) (by omega)
    have w4 : R (10*q - 2*(j+1)) (24*q+6 - 4*(j+1)) := cst (e3_1 (j+1) (by omega)) (by omega) (by omega)
    have w5 : R (24*q+6 - 4*(j+1)) (18*q+8 - 2*(j+1)) := cst (e1_1 (j+1) (by omega)) (by omega) (by omega)
    have w6 : R (18*q+8 - 2*(j+1)) (24*q+8 - 4*(j+1)) := cst (e0_2 (j+1) (by omega)) (by omega) (by omega)
    have w7 : R (24*q+8 - 4*(j+1)) (14*q+8 - 2*(j+1)) := cst (e2_1 (j+1) (by omega)) (by omega) (by omega)
    have w8 : R (14*q+8 - 2*(j+1)) (14*q+14 + 2*(j+0)) := cst (e3_2 (j+0) (by omega)) (by omega) (by omega)
    have w9 : R (14*q+14 + 2*(j+0)) (6 + 4*(j+0)) := cst (e2_2 (j+0) (by omega)) (by omega) (by omega)
    exact cst (tr (tr (tr (tr (tr (tr (tr (tr (tr w0 w1) w2) w3) w4) w5) w6) w7) w8) w9) rfl (by omega)
  have G0_1 : ∀ j, j + 1 ≤ q-2 → R (6 + 4*(0)) (6 + 4*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g0_1 j (by omega)
      exact tr i (cst (hR.symm w) (by omega) (by omega))
  have g0_2 : ∀ j, j + 2 < q-2 → R (18*q+8 - 2*(j+2)) (18*q+8 - 2*(j+1)) := by
    intro j hj
    have w0 : R (18*q+8 - 2*(j+2)) (24*q+8 - 4*(j+2)) := cst (e0_2 (j+2) (by omega)) (by omega) (by omega)
    have w1 : R (24*q+8 - 4*(j+2)) (14*q+8 - 2*(j+2)) := cst (e2_1 (j+2) (by omega)) (by omega) (by omega)
    have w2 : R (14*q+8 - 2*(j+2)) (14*q+14 + 2*(j+1)) := cst (e3_2 (j+1) (by omega)) (by omega) (by omega)
    have w3 : R (14*q+14 + 2*(j+1)) (6 + 4*(j+1)) := cst (e2_2 (j+1) (by omega)) (by omega) (by omega)
    have w4 : R (6 + 4*(j+1)) (18*q+14 + 2*(j+1)) := cst (e0_1 (j+1) (by omega)) (by omega) (by omega)
    have w5 : R (18*q+14 + 2*(j+1)) (8 + 4*(j+0)) := cst (e1_2 (j+0) (by omega)) (by omega) (by omega)
    have w6 : R (8 + 4*(j+0)) (10*q+8 + 2*(j+0)) := cst (e3_0 (j+0) (by omega)) (by omega) (by omega)
    have w7 : R (10*q+8 + 2*(j+0)) (10*q - 2*(j+1)) := cst (e2_0 (j+1) (by omega)) (by omega) (by omega)
    have w8 : R (10*q - 2*(j+1)) (24*q+6 - 4*(j+1)) := cst (e3_1 (j+1) (by omega)) (by omega) (by omega)
    have w9 : R (24*q+6 - 4*(j+1)) (18*q+8 - 2*(j+1)) := cst (e1_1 (j+1) (by omega)) (by omega) (by omega)
    exact cst (tr (tr (tr (tr (tr (tr (tr (tr (tr w0 w1) w2) w3) w4) w5) w6) w7) w8) w9) rfl (by omega)
  have G0_2 : ∀ j, j + 2 ≤ q-2 → R (18*q+8 - 2*(1)) (18*q+8 - 2*(j+1)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g0_2 j (by omega)
      exact tr i (cst (hR.symm w) (by omega) (by omega))
  have g1_0 : ∀ j, j + 0 < q-3 → R (6*q+6 + 2*(j+0)) (6*q+6 + 2*(j+1)) := by
    intro j hj
    have w0 : R (6*q+6 + 2*(j+0)) (6*q-2 - 2*(j+0)) := cst (e1_0 (j+0) (by omega)) (by omega) (by omega)
    have w1 : R (6*q-2 - 2*(j+0)) (6*q+6 + 2*(j+1)) := cst (e0_0 (j+1) (by omega)) (by omega) (by omega)
    exact cst (tr w0 w1) rfl (by omega)
  have G1_0 : ∀ j, j + 0 ≤ q-3 → R (6*q+6 + 2*(0)) (6*q+6 + 2*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g1_0 j (by omega)
      exact tr i (cst w (by omega) (by omega))
  have g1_1 : ∀ j, j + 2 < q-2 → R (24*q+6 - 4*(j+2)) (24*q+6 - 4*(j+1)) := by
    intro j hj
    have w0 : R (24*q+6 - 4*(j+2)) (18*q+8 - 2*(j+2)) := cst (e1_1 (j+2) (by omega)) (by omega) (by omega)
    have w1 : R (18*q+8 - 2*(j+2)) (24*q+8 - 4*(j+2)) := cst (e0_2 (j+2) (by omega)) (by omega) (by omega)
    have w2 : R (24*q+8 - 4*(j+2)) (14*q+8 - 2*(j+2)) := cst (e2_1 (j+2) (by omega)) (by omega) (by omega)
    have w3 : R (14*q+8 - 2*(j+2)) (14*q+14 + 2*(j+1)) := cst (e3_2 (j+1) (by omega)) (by omega) (by omega)
    have w4 : R (14*q+14 + 2*(j+1)) (6 + 4*(j+1)) := cst (e2_2 (j+1) (by omega)) (by omega) (by omega)
    have w5 : R (6 + 4*(j+1)) (18*q+14 + 2*(j+1)) := cst (e0_1 (j+1) (by omega)) (by omega) (by omega)
    have w6 : R (18*q+14 + 2*(j+1)) (8 + 4*(j+0)) := cst (e1_2 (j+0) (by omega)) (by omega) (by omega)
    have w7 : R (8 + 4*(j+0)) (10*q+8 + 2*(j+0)) := cst (e3_0 (j+0) (by omega)) (by omega) (by omega)
    have w8 : R (10*q+8 + 2*(j+0)) (10*q - 2*(j+1)) := cst (e2_0 (j+1) (by omega)) (by omega) (by omega)
    have w9 : R (10*q - 2*(j+1)) (24*q+6 - 4*(j+1)) := cst (e3_1 (j+1) (by omega)) (by omega) (by omega)
    exact cst (tr (tr (tr (tr (tr (tr (tr (tr (tr w0 w1) w2) w3) w4) w5) w6) w7) w8) w9) rfl (by omega)
  have G1_1 : ∀ j, j + 2 ≤ q-2 → R (24*q+6 - 4*(1)) (24*q+6 - 4*(j+1)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g1_1 j (by omega)
      exact tr i (cst (hR.symm w) (by omega) (by omega))
  have g1_2 : ∀ j, j + 1 < q-3 → R (18*q+16 + 2*(j+1)) (18*q+16 + 2*(j+0)) := by
    intro j hj
    have w0 : R (18*q+16 + 2*(j+1)) (8 + 4*(j+1)) := cst (e1_2 (j+1) (by omega)) (by omega) (by omega)
    have w1 : R (8 + 4*(j+1)) (10*q+8 + 2*(j+1)) := cst (e3_0 (j+1) (by omega)) (by omega) (by omega)
    have w2 : R (10*q+8 + 2*(j+1)) (10*q - 2*(j+2)) := cst (e2_0 (j+2) (by omega)) (by omega) (by omega)
    have w3 : R (10*q - 2*(j+2)) (24*q+6 - 4*(j+2)) := cst (e3_1 (j+2) (by omega)) (by omega) (by omega)
    have w4 : R (24*q+6 - 4*(j+2)) (18*q+8 - 2*(j+2)) := cst (e1_1 (j+2) (by omega)) (by omega) (by omega)
    have w5 : R (18*q+8 - 2*(j+2)) (24*q+8 - 4*(j+2)) := cst (e0_2 (j+2) (by omega)) (by omega) (by omega)
    have w6 : R (24*q+8 - 4*(j+2)) (14*q+8 - 2*(j+2)) := cst (e2_1 (j+2) (by omega)) (by omega) (by omega)
    have w7 : R (14*q+8 - 2*(j+2)) (14*q+14 + 2*(j+1)) := cst (e3_2 (j+1) (by omega)) (by omega) (by omega)
    have w8 : R (14*q+14 + 2*(j+1)) (6 + 4*(j+1)) := cst (e2_2 (j+1) (by omega)) (by omega) (by omega)
    have w9 : R (6 + 4*(j+1)) (18*q+14 + 2*(j+1)) := cst (e0_1 (j+1) (by omega)) (by omega) (by omega)
    exact cst (tr (tr (tr (tr (tr (tr (tr (tr (tr w0 w1) w2) w3) w4) w5) w6) w7) w8) w9) rfl (by omega)
  have G1_2 : ∀ j, j + 1 ≤ q-3 → R (18*q+16 + 2*(0)) (18*q+16 + 2*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g1_2 j (by omega)
      exact tr i (cst (hR.symm w) (by omega) (by omega))
  have g2_0 : ∀ j, j + 2 < q-2 → R (10*q+6 + 2*(j+2)) (10*q+6 + 2*(j+1)) := by
    intro j hj
    have w0 : R (10*q+6 + 2*(j+2)) (10*q - 2*(j+2)) := cst (e2_0 (j+2) (by omega)) (by omega) (by omega)
    have w1 : R (10*q - 2*(j+2)) (24*q+6 - 4*(j+2)) := cst (e3_1 (j+2) (by omega)) (by omega) (by omega)
    have w2 : R (24*q+6 - 4*(j+2)) (18*q+8 - 2*(j+2)) := cst (e1_1 (j+2) (by omega)) (by omega) (by omega)
    have w3 : R (18*q+8 - 2*(j+2)) (24*q+8 - 4*(j+2)) := cst (e0_2 (j+2) (by omega)) (by omega) (by omega)
    have w4 : R (24*q+8 - 4*(j+2)) (14*q+8 - 2*(j+2)) := cst (e2_1 (j+2) (by omega)) (by omega) (by omega)
    have w5 : R (14*q+8 - 2*(j+2)) (14*q+14 + 2*(j+1)) := cst (e3_2 (j+1) (by omega)) (by omega) (by omega)
    have w6 : R (14*q+14 + 2*(j+1)) (6 + 4*(j+1)) := cst (e2_2 (j+1) (by omega)) (by omega) (by omega)
    have w7 : R (6 + 4*(j+1)) (18*q+14 + 2*(j+1)) := cst (e0_1 (j+1) (by omega)) (by omega) (by omega)
    have w8 : R (18*q+14 + 2*(j+1)) (8 + 4*(j+0)) := cst (e1_2 (j+0) (by omega)) (by omega) (by omega)
    have w9 : R (8 + 4*(j+0)) (10*q+8 + 2*(j+0)) := cst (e3_0 (j+0) (by omega)) (by omega) (by omega)
    exact cst (tr (tr (tr (tr (tr (tr (tr (tr (tr w0 w1) w2) w3) w4) w5) w6) w7) w8) w9) rfl (by omega)
  have G2_0 : ∀ j, j + 2 ≤ q-2 → R (10*q+6 + 2*(1)) (10*q+6 + 2*(j+1)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g2_0 j (by omega)
      exact tr i (cst (hR.symm w) (by omega) (by omega))
  have g2_1 : ∀ j, j + 2 < q-2 → R (24*q+8 - 4*(j+2)) (24*q+8 - 4*(j+1)) := by
    intro j hj
    have w0 : R (24*q+8 - 4*(j+2)) (14*q+8 - 2*(j+2)) := cst (e2_1 (j+2) (by omega)) (by omega) (by omega)
    have w1 : R (14*q+8 - 2*(j+2)) (14*q+14 + 2*(j+1)) := cst (e3_2 (j+1) (by omega)) (by omega) (by omega)
    have w2 : R (14*q+14 + 2*(j+1)) (6 + 4*(j+1)) := cst (e2_2 (j+1) (by omega)) (by omega) (by omega)
    have w3 : R (6 + 4*(j+1)) (18*q+14 + 2*(j+1)) := cst (e0_1 (j+1) (by omega)) (by omega) (by omega)
    have w4 : R (18*q+14 + 2*(j+1)) (8 + 4*(j+0)) := cst (e1_2 (j+0) (by omega)) (by omega) (by omega)
    have w5 : R (8 + 4*(j+0)) (10*q+8 + 2*(j+0)) := cst (e3_0 (j+0) (by omega)) (by omega) (by omega)
    have w6 : R (10*q+8 + 2*(j+0)) (10*q - 2*(j+1)) := cst (e2_0 (j+1) (by omega)) (by omega) (by omega)
    have w7 : R (10*q - 2*(j+1)) (24*q+6 - 4*(j+1)) := cst (e3_1 (j+1) (by omega)) (by omega) (by omega)
    have w8 : R (24*q+6 - 4*(j+1)) (18*q+8 - 2*(j+1)) := cst (e1_1 (j+1) (by omega)) (by omega) (by omega)
    have w9 : R (18*q+8 - 2*(j+1)) (24*q+8 - 4*(j+1)) := cst (e0_2 (j+1) (by omega)) (by omega) (by omega)
    exact cst (tr (tr (tr (tr (tr (tr (tr (tr (tr w0 w1) w2) w3) w4) w5) w6) w7) w8) w9) rfl (by omega)
  have G2_1 : ∀ j, j + 2 ≤ q-2 → R (24*q+8 - 4*(1)) (24*q+8 - 4*(j+1)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g2_1 j (by omega)
      exact tr i (cst (hR.symm w) (by omega) (by omega))
  have g2_2 : ∀ j, j + 1 < q-2 → R (14*q+14 + 2*(j+1)) (14*q+14 + 2*(j+0)) := by
    intro j hj
    have w0 : R (14*q+14 + 2*(j+1)) (6 + 4*(j+1)) := cst (e2_2 (j+1) (by omega)) (by omega) (by omega)
    have w1 : R (6 + 4*(j+1)) (18*q+14 + 2*(j+1)) := cst (e0_1 (j+1) (by omega)) (by omega) (by omega)
    have w2 : R (18*q+14 + 2*(j+1)) (8 + 4*(j+0)) := cst (e1_2 (j+0) (by omega)) (by omega) (by omega)
    have w3 : R (8 + 4*(j+0)) (10*q+8 + 2*(j+0)) := cst (e3_0 (j+0) (by omega)) (by omega) (by omega)
    have w4 : R (10*q+8 + 2*(j+0)) (10*q - 2*(j+1)) := cst (e2_0 (j+1) (by omega)) (by omega) (by omega)
    have w5 : R (10*q - 2*(j+1)) (24*q+6 - 4*(j+1)) := cst (e3_1 (j+1) (by omega)) (by omega) (by omega)
    have w6 : R (24*q+6 - 4*(j+1)) (18*q+8 - 2*(j+1)) := cst (e1_1 (j+1) (by omega)) (by omega) (by omega)
    have w7 : R (18*q+8 - 2*(j+1)) (24*q+8 - 4*(j+1)) := cst (e0_2 (j+1) (by omega)) (by omega) (by omega)
    have w8 : R (24*q+8 - 4*(j+1)) (14*q+8 - 2*(j+1)) := cst (e2_1 (j+1) (by omega)) (by omega) (by omega)
    have w9 : R (14*q+8 - 2*(j+1)) (14*q+14 + 2*(j+0)) := cst (e3_2 (j+0) (by omega)) (by omega) (by omega)
    exact cst (tr (tr (tr (tr (tr (tr (tr (tr (tr w0 w1) w2) w3) w4) w5) w6) w7) w8) w9) rfl (by omega)
  have G2_2 : ∀ j, j + 1 ≤ q-2 → R (14*q+14 + 2*(0)) (14*q+14 + 2*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g2_2 j (by omega)
      exact tr i (cst (hR.symm w) (by omega) (by omega))
  have g3_0 : ∀ j, j + 1 < q-3 → R (8 + 4*(j+1)) (8 + 4*(j+0)) := by
    intro j hj
    have w0 : R (8 + 4*(j+1)) (10*q+8 + 2*(j+1)) := cst (e3_0 (j+1) (by omega)) (by omega) (by omega)
    have w1 : R (10*q+8 + 2*(j+1)) (10*q - 2*(j+2)) := cst (e2_0 (j+2) (by omega)) (by omega) (by omega)
    have w2 : R (10*q - 2*(j+2)) (24*q+6 - 4*(j+2)) := cst (e3_1 (j+2) (by omega)) (by omega) (by omega)
    have w3 : R (24*q+6 - 4*(j+2)) (18*q+8 - 2*(j+2)) := cst (e1_1 (j+2) (by omega)) (by omega) (by omega)
    have w4 : R (18*q+8 - 2*(j+2)) (24*q+8 - 4*(j+2)) := cst (e0_2 (j+2) (by omega)) (by omega) (by omega)
    have w5 : R (24*q+8 - 4*(j+2)) (14*q+8 - 2*(j+2)) := cst (e2_1 (j+2) (by omega)) (by omega) (by omega)
    have w6 : R (14*q+8 - 2*(j+2)) (14*q+14 + 2*(j+1)) := cst (e3_2 (j+1) (by omega)) (by omega) (by omega)
    have w7 : R (14*q+14 + 2*(j+1)) (6 + 4*(j+1)) := cst (e2_2 (j+1) (by omega)) (by omega) (by omega)
    have w8 : R (6 + 4*(j+1)) (18*q+14 + 2*(j+1)) := cst (e0_1 (j+1) (by omega)) (by omega) (by omega)
    have w9 : R (18*q+14 + 2*(j+1)) (8 + 4*(j+0)) := cst (e1_2 (j+0) (by omega)) (by omega) (by omega)
    exact cst (tr (tr (tr (tr (tr (tr (tr (tr (tr w0 w1) w2) w3) w4) w5) w6) w7) w8) w9) rfl (by omega)
  have G3_0 : ∀ j, j + 1 ≤ q-3 → R (8 + 4*(0)) (8 + 4*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g3_0 j (by omega)
      exact tr i (cst (hR.symm w) (by omega) (by omega))
  have g3_1 : ∀ j, j + 2 < q-2 → R (10*q - 2*(j+2)) (10*q - 2*(j+1)) := by
    intro j hj
    have w0 : R (10*q - 2*(j+2)) (24*q+6 - 4*(j+2)) := cst (e3_1 (j+2) (by omega)) (by omega) (by omega)
    have w1 : R (24*q+6 - 4*(j+2)) (18*q+8 - 2*(j+2)) := cst (e1_1 (j+2) (by omega)) (by omega) (by omega)
    have w2 : R (18*q+8 - 2*(j+2)) (24*q+8 - 4*(j+2)) := cst (e0_2 (j+2) (by omega)) (by omega) (by omega)
    have w3 : R (24*q+8 - 4*(j+2)) (14*q+8 - 2*(j+2)) := cst (e2_1 (j+2) (by omega)) (by omega) (by omega)
    have w4 : R (14*q+8 - 2*(j+2)) (14*q+14 + 2*(j+1)) := cst (e3_2 (j+1) (by omega)) (by omega) (by omega)
    have w5 : R (14*q+14 + 2*(j+1)) (6 + 4*(j+1)) := cst (e2_2 (j+1) (by omega)) (by omega) (by omega)
    have w6 : R (6 + 4*(j+1)) (18*q+14 + 2*(j+1)) := cst (e0_1 (j+1) (by omega)) (by omega) (by omega)
    have w7 : R (18*q+14 + 2*(j+1)) (8 + 4*(j+0)) := cst (e1_2 (j+0) (by omega)) (by omega) (by omega)
    have w8 : R (8 + 4*(j+0)) (10*q+8 + 2*(j+0)) := cst (e3_0 (j+0) (by omega)) (by omega) (by omega)
    have w9 : R (10*q+8 + 2*(j+0)) (10*q - 2*(j+1)) := cst (e2_0 (j+1) (by omega)) (by omega) (by omega)
    exact cst (tr (tr (tr (tr (tr (tr (tr (tr (tr w0 w1) w2) w3) w4) w5) w6) w7) w8) w9) rfl (by omega)
  have G3_1 : ∀ j, j + 2 ≤ q-2 → R (10*q - 2*(1)) (10*q - 2*(j+1)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g3_1 j (by omega)
      exact tr i (cst (hR.symm w) (by omega) (by omega))
  have g3_2 : ∀ j, j + 1 < q-2 → R (14*q+6 - 2*(j+1)) (14*q+6 - 2*(j+0)) := by
    intro j hj
    have w0 : R (14*q+6 - 2*(j+1)) (14*q+14 + 2*(j+1)) := cst (e3_2 (j+1) (by omega)) (by omega) (by omega)
    have w1 : R (14*q+14 + 2*(j+1)) (6 + 4*(j+1)) := cst (e2_2 (j+1) (by omega)) (by omega) (by omega)
    have w2 : R (6 + 4*(j+1)) (18*q+14 + 2*(j+1)) := cst (e0_1 (j+1) (by omega)) (by omega) (by omega)
    have w3 : R (18*q+14 + 2*(j+1)) (8 + 4*(j+0)) := cst (e1_2 (j+0) (by omega)) (by omega) (by omega)
    have w4 : R (8 + 4*(j+0)) (10*q+8 + 2*(j+0)) := cst (e3_0 (j+0) (by omega)) (by omega) (by omega)
    have w5 : R (10*q+8 + 2*(j+0)) (10*q - 2*(j+1)) := cst (e2_0 (j+1) (by omega)) (by omega) (by omega)
    have w6 : R (10*q - 2*(j+1)) (24*q+6 - 4*(j+1)) := cst (e3_1 (j+1) (by omega)) (by omega) (by omega)
    have w7 : R (24*q+6 - 4*(j+1)) (18*q+8 - 2*(j+1)) := cst (e1_1 (j+1) (by omega)) (by omega) (by omega)
    have w8 : R (18*q+8 - 2*(j+1)) (24*q+8 - 4*(j+1)) := cst (e0_2 (j+1) (by omega)) (by omega) (by omega)
    have w9 : R (24*q+8 - 4*(j+1)) (14*q+8 - 2*(j+1)) := cst (e2_1 (j+1) (by omega)) (by omega) (by omega)
    exact cst (tr (tr (tr (tr (tr (tr (tr (tr (tr w0 w1) w2) w3) w4) w5) w6) w7) w8) w9) rfl (by omega)
  have G3_2 : ∀ j, j + 1 ≤ q-2 → R (14*q+6 - 2*(0)) (14*q+6 - 2*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g3_2 j (by omega)
      exact tr i (cst (hR.symm w) (by omega) (by omega))
  have g4_2 : ∀ j, j + 0 < 3*q-2 → R (3 + 2*(j+0)) (3 + 2*(j+1)) := by
    intro j hj
    have w0 : R (3 + 2*(j+0)) (24*q+7 - 2*(j+0)) := cst (e4_2 (j+0) (by omega)) (by omega) (by omega)
    have w1 : R (24*q+7 - 2*(j+0)) (5 + 2*(j+0)) := cst (e5_2 (j+0) (by omega)) (by omega) (by omega)
    exact cst (tr w0 w1) rfl (by omega)
  have G4_2 : ∀ j, j + 0 ≤ 3*q-2 → R (3 + 2*(0)) (3 + 2*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g4_2 j (by omega)
      exact tr i (cst w (by omega) (by omega))
  have g5_2 : ∀ j, j + 0 < 3*q-2 → R (24*q+7 - 2*(j+0)) (24*q+7 - 2*(j+1)) := by
    intro j hj
    have w0 : R (24*q+7 - 2*(j+0)) (5 + 2*(j+0)) := cst (e5_2 (j+0) (by omega)) (by omega) (by omega)
    have w1 : R (5 + 2*(j+0)) (24*q+7 - 2*(j+1)) := cst (e4_2 (j+1) (by omega)) (by omega) (by omega)
    exact cst (tr w0 w1) rfl (by omega)
  have G5_2 : ∀ j, j + 0 ≤ 3*q-2 → R (24*q+7 - 2*(0)) (24*q+7 - 2*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g5_2 j (by omega)
      exact tr i (cst w (by omega) (by omega))
  have g6_2 : ∀ j, j + 0 < 3*q-3 → R (12*q+7 + 2*(j+0)) (12*q+7 + 2*(j+1)) := by
    intro j hj
    have w0 : R (12*q+7 + 2*(j+0)) (12*q+3 - 2*(j+0)) := cst (e6_2 (j+0) (by omega)) (by omega) (by omega)
    have w1 : R (12*q+3 - 2*(j+0)) (12*q+9 + 2*(j+0)) := cst (e7_2 (j+0) (by omega)) (by omega) (by omega)
    exact cst (tr w0 w1) rfl (by omega)
  have G6_2 : ∀ j, j + 0 ≤ 3*q-3 → R (12*q+7 + 2*(0)) (12*q+7 + 2*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g6_2 j (by omega)
      exact tr i (cst w (by omega) (by omega))
  have g7_2 : ∀ j, j + 0 < 3*q-3 → R (12*q+3 - 2*(j+0)) (12*q+3 - 2*(j+1)) := by
    intro j hj
    have w0 : R (12*q+3 - 2*(j+0)) (12*q+9 + 2*(j+0)) := cst (e7_2 (j+0) (by omega)) (by omega) (by omega)
    have w1 : R (12*q+9 + 2*(j+0)) (12*q+3 - 2*(j+1)) := cst (e6_2 (j+1) (by omega)) (by omega) (by omega)
    exact cst (tr w0 w1) rfl (by omega)
  have G7_2 : ∀ j, j + 0 ≤ 3*q-3 → R (12*q+3 - 2*(0)) (12*q+3 - 2*(j+0)) := by
    intro j
    induction j with
    | zero => intro _; exact cst (hR.refl _) rfl (by omega)
    | succ j ih =>
      intro hj
      have i := ih (by omega)
      have w := g7_2 j (by omega)
      exact tr i (cst w (by omega) (by omega))
  have n0 : R 2 (2) := hR.refl _
  have n1 : R 2 (12*q+6) := tr n0 (cst (st (2) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l21 q (by omega)).1 : R (2) (12*q+6))
  have n2 : R 2 (10*q+4) := tr n0 (hR.symm (cst (st (10*q+4) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l18 q (by omega)).2.1 : R (10*q+4) (2)))
  have n3 : R 2 (6*q+4) := tr n1 (cst (st (12*q+6) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l25 q (by omega)).2.1 : R (12*q+6) (6*q+4))
  have n4 : R 2 (6*q+2) := tr n2 (hR.symm (cst (st (6*q+2) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l17 q (by omega)).1 : R (6*q+2) (10*q+4)))
  have n5 : R 2 (12*q+5) := tr n3 (cst (st (6*q+4) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l16 q (by omega)).2.1 : R (6*q+4) (12*q+5))
  have n6 : R 2 (18*q+10) := tr n4 (hR.symm (cst (st (18*q+10) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l25 q (by omega)).1 : R (18*q+10) (6*q+2)))
  have n7 : R 2 (12*q+7) := tr n5 (cst (st (12*q+5) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l12 q (by omega)).2.2 : R (12*q+5) (12*q+7))
  have n8 : R 2 (6*q+1) := tr n6 (hR.symm (cst (st (6*q+1) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l16 q (by omega)).2.2 : R (6*q+1) (18*q+10)))
  have n9 : R 2 (18*q+1) := tr n7 (cst (G6_2 (3*q-3) (by omega)) (by omega) (by omega) : R (12*q+7) (18*q+1))
  have n10 : R 2 (12*q+3) := tr n7 (cst (e6_2 (0) (by omega)) (by omega) (by omega) : R (12*q+7) (12*q+3))
  have n11 : R 2 (18*q+11) := tr n8 (hR.symm (cst (e5_2 (3*q-2) (by omega)) (by omega) (by omega) : R (18*q+11) (6*q+1)))
  have n12 : R 2 (6*q+9) := tr n9 (cst (e6_2 (3*q-3) (by omega)) (by omega) (by omega) : R (18*q+1) (6*q+9))
  have n13 : R 2 (24*q+7) := tr n11 (hR.symm (cst (G5_2 (3*q-2) (by omega)) (by omega) (by omega) : R (24*q+7) (18*q+11)))
  have n14 : R 2 (18*q+3) := tr n12 (cst (e7_2 (3*q-3) (by omega)) (by omega) (by omega) : R (6*q+9) (18*q+3))
  have n15 : R 2 (3) := tr n13 (hR.symm (cst (e4_2 (0) (by omega)) (by omega) (by omega) : R (3) (24*q+7)))
  have n16 : R 2 (18*q+5) := tr n14 (a1 : R (18*q+3) (18*q+5))
  have n17 : R 2 (18*q+14) := tr n15 (hR.symm (cst (st (18*q+14) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l14 q (by omega)).2.1 : R (18*q+14) (3)))
  have n18 : R 2 (18*q+9) := tr n16 (cst (st (18*q+5) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l11 q (by omega)).2.2 : R (18*q+5) (18*q+9))
  have n19 : R 2 (6) := tr n17 (hR.symm (cst (e0_1 (0) (by omega)) (by omega) (by omega) : R (6) (18*q+14)))
  have n20 : R 2 (24*q+14) := tr n18 (a2 : R (18*q+9) (24*q+14))
  have n21 : R 2 (4*q-6) := tr n19 (cst (G0_1 (q-3) (by omega)) (by omega) (by omega) : R (6) (4*q-6))
  have n22 : R 2 (14*q+14) := tr n19 (hR.symm (cst (e2_2 (0) (by omega)) (by omega) (by omega) : R (14*q+14) (6)))
  have n23 : R 2 (6*q+5) := tr n20 (cst (st (24*q+14) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l26 q (by omega)).2 : R (24*q+14) (6*q+5))
  have n24 : R 2 (20*q+8) := tr n21 (cst (e0_1 (q-3) (by omega)) (by omega) (by omega) : R (4*q-6) (20*q+8))
  have n25 : R 2 (16*q+8) := tr n21 (hR.symm (cst (e2_2 (q-3) (by omega)) (by omega) (by omega) : R (16*q+8) (4*q-6)))
  have n26 : R 2 (14*q+6) := tr n22 (hR.symm (cst (e3_2 (0) (by omega)) (by omega) (by omega) : R (14*q+6) (14*q+14)))
  have n27 : R 2 (24*q+15) := tr n23 (cst (st (6*q+5) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l29 q (by omega)).1 : R (6*q+5) (24*q+15))
  have n28 : R 2 (18*q+16) := tr n24 (hR.symm (cst (G1_2 (q-4) (by omega)) (by omega) (by omega) : R (18*q+16) (20*q+8)))
  have n29 : R 2 (12*q+12) := tr n25 (hR.symm (cst (e3_2 (q-3) (by omega)) (by omega) (by omega) : R (12*q+12) (16*q+8)))
  have n30 : R 2 (24*q+4) := tr n26 (hR.symm (cst (e2_1 (1) (by omega)) (by omega) (by omega) : R (24*q+4) (14*q+6)))
  have n31 : R 2 (24*q+11) := tr n27 (cst (st (24*q+15) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l28 q (by omega)).2 : R (24*q+15) (24*q+11))
  have n32 : R 2 (8) := tr n28 (cst (e1_2 (0) (by omega)) (by omega) (by omega) : R (18*q+16) (8))
  have n33 : R 2 (20*q+16) := tr n29 (hR.symm (cst (st (20*q+16) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l24 q (by omega)).2.2 : R (20*q+16) (12*q+12)))
  have n34 : R 2 (18*q+6) := tr n30 (hR.symm (cst (e0_2 (1) (by omega)) (by omega) (by omega) : R (18*q+6) (24*q+4)))
  have n35 : R 2 (24*q+16) := tr n31 (cst (st (24*q+11) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l31 q (by omega)).1 : R (24*q+11) (24*q+16))
  have n36 : R 2 (10*q+8) := tr n32 (cst (e3_0 (0) (by omega)) (by omega) (by omega) : R (8) (10*q+8))
  have n37 : R 2 (4*q+4) := tr n33 (hR.symm (cst (st (4*q+4) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l20 q (by omega)).2.2 : R (4*q+4) (20*q+16)))
  have n38 : R 2 (24*q+2) := tr n34 (hR.symm (cst (e1_1 (1) (by omega)) (by omega) (by omega) : R (24*q+2) (18*q+6)))
  have n39 : R 2 (24*q+9) := tr n35 (cst (st (24*q+16) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l30 q (by omega)).2 : R (24*q+16) (24*q+9))
  have n40 : R 2 (10*q-2) := tr n36 (cst (e2_0 (1) (by omega)) (by omega) (by omega) : R (10*q+8) (10*q-2))
  have n41 : R 2 (8*q) := tr n37 (hR.symm (cst (e1_0 (q-3) (by omega)) (by omega) (by omega) : R (8*q) (4*q+4)))
  have n42 : R 2 (24*q+17) := tr n39 (cst (st (24*q+9) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l33 q (by omega)).1 : R (24*q+9) (24*q+17))
  have n43 : R 2 (6*q+6) := tr n41 (hR.symm (cst (G1_0 (q-3) (by omega)) (by omega) (by omega) : R (6*q+6) (8*q)))
  have n44 : R 2 (24*q+18) := tr n42 (a0 : R (24*q+17) (24*q+18))
  have n45 : R 2 (6*q) := tr n43 (hR.symm (cst (e0_0 (0) (by omega)) (by omega) (by omega) : R (6*q) (6*q+6)))
  have n46 : R 2 (18*q+7) := tr n44 (cst (st (24*q+18) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l34 q (by omega)).2 : R (24*q+18) (18*q+7))
  have n47 : R 2 (6*q+3) := tr n45 (hR.symm (cst (st (6*q+3) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l14 q (by omega)).2.2 : R (6*q+3) (6*q)))
  have n48 : R 2 (6*q+7) := tr n46 (cst (st (18*q+7) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l10 q (by omega)).2.2 : R (18*q+7) (6*q+7))
  have n49 : R 2 (24*q+10) := tr n47 (hR.symm (cst (st (24*q+10) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l15 q (by omega)).2.1 : R (24*q+10) (6*q+3)))
  have n50 : R 2 (4) := tr n48 (cst (st (6*q+7) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l15 q (by omega)).2.2 : R (6*q+7) (4))
  have n51 : R 2 (10*q+2) := tr n49 (hR.symm (cst (st (10*q+2) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l22 q (by omega)).2.2 : R (10*q+2) (24*q+10)))
  have n52 : R 2 (10*q+6) := tr n50 (cst (st (4) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l22 q (by omega)).2.1 : R (4) (10*q+6))
  have n53 : R 2 (24*q+12) := tr n51 (hR.symm (cst (st (24*q+12) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l18 q (by omega)).1 : R (24*q+12) (10*q+2)))
  have n54 : R 2 (10*q) := tr n52 (cst (e2_0 (0) (by omega)) (by omega) (by omega) : R (10*q+6) (10*q))
  have n55 : R 2 (12*q+4) := tr n53 (hR.symm (cst (st (12*q+4) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l21 q (by omega)).2.1 : R (12*q+4) (24*q+12)))
  have n56 : R 2 (24*q+6) := tr n54 (cst (e3_1 (0) (by omega)) (by omega) (by omega) : R (10*q) (24*q+6))
  have n57 : R 2 (4*q) := tr n55 (hR.symm (cst (st (4*q) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l19 q (by omega)).2.1 : R (4*q) (12*q+4)))
  have n58 : R 2 (18*q+8) := tr n56 (cst (e1_1 (0) (by omega)) (by omega) (by omega) : R (24*q+6) (18*q+8))
  have n59 : R 2 (8*q+2) := tr n57 (hR.symm (cst (st (8*q+2) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l23 q (by omega)).1 : R (8*q+2) (4*q)))
  have n60 : R 2 (24*q+8) := tr n58 (cst (e0_2 (0) (by omega)) (by omega) (by omega) : R (18*q+8) (24*q+8))
  have n61 : R 2 (4*q-2) := tr n59 (hR.symm (cst (st (4*q-2) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l20 q (by omega)).2.1 : R (4*q-2) (8*q+2)))
  have n62 : R 2 (14*q+8) := tr n60 (cst (e2_1 (0) (by omega)) (by omega) (by omega) : R (24*q+8) (14*q+8))
  have n63 : R 2 (16*q+10) := tr n61 (hR.symm (cst (st (16*q+10) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l24 q (by omega)).1 : R (16*q+10) (4*q-2)))
  have n64 : R 2 (14*q+12) := tr n62 (cst (st (14*q+8) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l22 q (by omega)).1 : R (14*q+8) (14*q+12))
  have n65 : R 2 (12*q+10) := tr n63 (hR.symm (cst (st (12*q+10) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l19 q (by omega)).1 : R (12*q+10) (16*q+10)))
  have n66 : R 2 (14*q+10) := tr n64 (cst (st (14*q+12) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l18 q (by omega)).2.2 : R (14*q+12) (14*q+10))
  have n67 : R 2 (12*q+8) := tr n65 (hR.symm (cst (st (12*q+8) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l21 q (by omega)).2.2 : R (12*q+8) (12*q+10)))
  have n68 : R 2 (20*q+12) := tr n66 (cst (st (14*q+10) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l17 q (by omega)).2.2 : R (14*q+10) (20*q+12))
  have n69 : R 2 (18*q+12) := tr n67 (hR.symm (cst (st (18*q+12) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l25 q (by omega)).2.2 : R (18*q+12) (12*q+8)))
  have n70 : R 2 (16*q+12) := tr n68 (cst (st (20*q+12) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l23 q (by omega)).2.1 : R (20*q+12) (16*q+12))
  have n71 : R 2 (4*q+2) := tr n69 (hR.symm (cst (st (4*q+2) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l17 q (by omega)).2.1 : R (4*q+2) (18*q+12)))
  have n72 : R 2 (20*q+10) := tr n70 (cst (st (16*q+12) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l20 q (by omega)).1 : R (16*q+12) (20*q+10))
  have n73 : R 2 (20*q+14) := tr n71 (hR.symm (cst (st (20*q+14) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l23 q (by omega)).2.2 : R (20*q+14) (4*q+2)))
  have n74 : R 2 (4*q-4) := tr n72 (cst (e1_2 (q-3) (by omega)) (by omega) (by omega) : R (20*q+10) (4*q-4))
  have n75 : R 2 (8*q+4) := tr n73 (hR.symm (cst (st (8*q+4) (by unfold dom; omega) (by omega) (by omega) (by omega)) rfl (l19 q (by omega)).2.2 : R (8*q+4) (20*q+14)))
  have n76 : R 2 (12*q+2) := tr n74 (cst (e3_0 (q-3) (by omega)) (by omega) (by omega) : R (4*q-4) (12*q+2))
  have A0_0 : ∀ j, j < q-2 → R 2 (6*q - 2*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ q-3) by omega) with e
    · exact tr n45 (cst (G0_0 (j-0) (by omega)) (by omega) (by omega))
  have A0_1 : ∀ j, j < q-2 → R 2 (6 + 4*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ q-3) by omega) with e
    · exact tr n19 (cst (G0_1 (j-0) (by omega)) (by omega) (by omega))
  have A0_2 : ∀ j, j < q-2 → R 2 (18*q+8 - 2*j) := by
    intro j hj
    rcases (show (1 ≤ j ∧ j ≤ q-3) ∨ j = 0 by omega) with e | e
    · exact tr n34 (cst (G0_2 (j-1) (by omega)) (by omega) (by omega))
    · exact cst n58 rfl (by omega)
  have A1_0 : ∀ j, j < q-2 → R 2 (6*q+6 + 2*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ q-3) by omega) with e
    · exact tr n43 (cst (G1_0 (j-0) (by omega)) (by omega) (by omega))
  have A1_1 : ∀ j, j < q-2 → R 2 (24*q+6 - 4*j) := by
    intro j hj
    rcases (show (1 ≤ j ∧ j ≤ q-3) ∨ j = 0 by omega) with e | e
    · exact tr n38 (cst (G1_1 (j-1) (by omega)) (by omega) (by omega))
    · exact cst n56 rfl (by omega)
  have A1_2 : ∀ j, j < q-2 → R 2 (18*q+16 + 2*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ q-4) ∨ j = q-3 by omega) with e | e
    · exact tr n28 (cst (G1_2 (j-0) (by omega)) (by omega) (by omega))
    · exact cst n72 rfl (by omega)
  have A2_0 : ∀ j, j < q-2 → R 2 (10*q+6 + 2*j) := by
    intro j hj
    rcases (show (1 ≤ j ∧ j ≤ q-3) ∨ j = 0 by omega) with e | e
    · exact tr n36 (cst (G2_0 (j-1) (by omega)) (by omega) (by omega))
    · exact cst n52 rfl (by omega)
  have A2_1 : ∀ j, j < q-2 → R 2 (24*q+8 - 4*j) := by
    intro j hj
    rcases (show (1 ≤ j ∧ j ≤ q-3) ∨ j = 0 by omega) with e | e
    · exact tr n30 (cst (G2_1 (j-1) (by omega)) (by omega) (by omega))
    · exact cst n60 rfl (by omega)
  have A2_2 : ∀ j, j < q-2 → R 2 (14*q+14 + 2*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ q-3) by omega) with e
    · exact tr n22 (cst (G2_2 (j-0) (by omega)) (by omega) (by omega))
  have A3_0 : ∀ j, j < q-2 → R 2 (8 + 4*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ q-4) ∨ j = q-3 by omega) with e | e
    · exact tr n32 (cst (G3_0 (j-0) (by omega)) (by omega) (by omega))
    · exact cst n74 rfl (by omega)
  have A3_1 : ∀ j, j < q-2 → R 2 (10*q - 2*j) := by
    intro j hj
    rcases (show (1 ≤ j ∧ j ≤ q-3) ∨ j = 0 by omega) with e | e
    · exact tr n40 (cst (G3_1 (j-1) (by omega)) (by omega) (by omega))
    · exact cst n54 rfl (by omega)
  have A3_2 : ∀ j, j < q-2 → R 2 (14*q+6 - 2*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ q-3) by omega) with e
    · exact tr n26 (cst (G3_2 (j-0) (by omega)) (by omega) (by omega))
  have A4_2 : ∀ j, j < 3*q-1 → R 2 (3 + 2*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ 3*q-2) by omega) with e
    · exact tr n15 (cst (G4_2 (j-0) (by omega)) (by omega) (by omega))
  have A5_2 : ∀ j, j < 3*q-1 → R 2 (24*q+7 - 2*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ 3*q-2) by omega) with e
    · exact tr n13 (cst (G5_2 (j-0) (by omega)) (by omega) (by omega))
  have A6_2 : ∀ j, j < 3*q-2 → R 2 (12*q+7 + 2*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ 3*q-3) by omega) with e
    · exact tr n7 (cst (G6_2 (j-0) (by omega)) (by omega) (by omega))
  have A7_2 : ∀ j, j < 3*q-2 → R 2 (12*q+3 - 2*j) := by
    intro j hj
    rcases (show (0 ≤ j ∧ j ≤ 3*q-3) by omega) with e
    · exact tr n10 (cst (G7_2 (j-0) (by omega)) (by omega) (by omega))
  exact cov1 q hq (fun y => R 2 y) A0_0 A0_1 A0_2 A1_0 A1_1 A1_2 A2_0 A2_1 A2_2 A3_0 A3_1 A3_2 A4_2 A5_2 A6_2 A7_2
    n46 n16 n5 n17 n47 n49 n48 n3 n8 n4 n71 n66 n53 n2 n64 n65 n57 n75 n70 n61 n37 n0 n55 n67 n62 n50 n51 n59 n68 n73 n63 n76 n33 n6 n1 n69 n20 n14 n27 n23 n35 n31 n42 n39 n44 n18

end CycNineteen.B
end

section
open Equiv
namespace CycNineteen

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
end CycNineteen
end

section
open Equiv
namespace CycNineteen.B
private lemma iffA {G D N A : Prop} (n : ¬ N) (d : ¬ D) (h : G ↔ A) : ((G ∧ ¬ D) ∨ N) ↔ A := by tauto
private lemma iffN {G D N A : Prop} (n : N) (h : A) : ((G ∧ ¬ D) ∨ N) ↔ A := by tauto
private lemma iffD {G D N A : Prop} (d : D) (n : ¬ N) (h : ¬ A) : ((G ∧ ¬ D) ∨ N) ↔ A := by tauto

def L (q : ℕ) : ℕ → ℕ
  | 0 => 1
  | 1 => 3
  | 2 => 6
  | 3 => 6*q-4
  | 4 => 6*q-1
  | 5 => 6*q
  | 6 => 6*q+1
  | 7 => 6*q+4
  | 8 => 6*q+5
  | 9 => 6*q+7
  | 10 => 6*q+9
  | 11 => 12*q+4
  | 12 => 12*q+12
  | 13 => 12*q+13
  | 14 => 18*q+4
  | 15 => 18*q+6
  | 16 => 18*q+8
  | 17 => 18*q+9
  | 18 => 18*q+10
  | 19 => 18*q+13
  | 20 => 18*q+14
  | 21 => 18*q+15
  | 22 => 24*q+13
  | 23 => 24*q+14
  | 24 => 24*q+15
  | 25 => 24*q+16
  | 26 => 24*q+17
  | 27 => 24*q+18
  | _ => 0

def T0 : List Cor := [(0, 14, 23), (0, 18, 27), (0, 26, 15), (0, 27, 16), (1, 7, 19), (1, 19, 8), (1, 26, 16), (2, 9, 11), (2, 11, 12), (2, 21, 23), (3, 4, 24), (3, 15, 14), (3, 25, 4), (4, 14, 15), (5, 8, 25), (5, 17, 22), (5, 26, 8), (6, 22, 17), (7, 13, 26), (7, 26, 10), (9, 12, 24), (9, 23, 12), (10, 13, 20), (10, 21, 13), (11, 23, 21), (14, 22, 26), (14, 26, 17), (16, 26, 19)]
def T1 : List Cor := [(0, 14, 15), (0, 18, 27), (0, 26, 16), (0, 27, 23), (1, 7, 8), (1, 19, 16), (1, 26, 19), (2, 9, 12), (2, 11, 23), (2, 21, 11), (3, 4, 14), (3, 15, 4), (3, 25, 24), (4, 24, 25), (5, 6, 22), (5, 17, 6), (5, 26, 25), (7, 13, 10), (7, 19, 8), (8, 25, 26), (9, 11, 12), (9, 23, 24), (10, 13, 26), (10, 21, 20), (12, 24, 23), (13, 20, 21), (14, 22, 17), (14, 23, 26), (14, 26, 15), (16, 26, 27), (17, 22, 26), (23, 27, 26)]
def new : List (ℕ × ℕ) := [(5, 6), (6, 5), (7, 8), (8, 7), (20, 21), (21, 20), (23, 24), (23, 26), (23, 27), (24, 23), (24, 25), (25, 24), (25, 26), (26, 23), (26, 25), (26, 27), (27, 23), (27, 26)]
def del : List (ℕ × ℕ) := [(5, 8), (7, 26), (8, 5), (21, 23), (23, 21), (26, 7)]

def os : ℕ → List Op
  | 0 => [(true, 26, 27, 16), (false, 18, 27, 23)]
  | 1 => [(true, 7, 19, 8), (false, 26, 19, 16)]
  | 2 => [(true, 9, 11, 12), (false, 21, 11, 23)]
  | 3 => [(true, 25, 4, 24), (false, 15, 4, 14)]
  | 4 => [(true, 24, 3, 25), (false, 14, 3, 15)]
  | 5 => [(true, 26, 8, 25), (false, 17, 6, 22)]
  | 6 => [(false, 22, 5, 17)]
  | 7 => [(true, 13, 26, 10), (false, 19, 8, 1)]
  | 8 => [(true, 25, 5, 26), (false, 1, 7, 19)]
  | 9 => [(true, 23, 12, 24), (false, 11, 12, 2)]
  | 10 => [(true, 21, 13, 20), (false, 7, 13, 26)]
  | 11 => [(true, 12, 2, 9), (false, 23, 2, 21)]
  | 12 => [(true, 24, 9, 23), (false, 2, 9, 11)]
  | 13 => [(true, 20, 10, 21), (false, 26, 10, 7)]
  | 14 => [(true, 22, 26, 17), (true, 3, 15, 4), (false, 23, 26, 0), (false, 26, 15, 0)]
  | 15 => [(true, 4, 14, 3), (false, 0, 14, 26)]
  | 16 => [(true, 1, 26, 19), (false, 0, 26, 27)]
  | 17 => [(true, 6, 22, 5), (false, 14, 22, 26)]
  | 18 => []
  | 19 => [(true, 8, 1, 7), (false, 16, 1, 26)]
  | 20 => [(false, 10, 21, 13)]
  | 21 => [(true, 11, 23, 2), (false, 13, 20, 10)]
  | 22 => [(true, 5, 17, 6), (false, 26, 17, 14)]
  | 23 => [(true, 2, 21, 11), (false, 12, 24, 9), (false, 0, 27, 14), (false, 27, 26, 14)]
  | 24 => [(false, 9, 23, 12), (false, 3, 25, 4)]
  | 25 => [(false, 4, 24, 3), (false, 5, 26, 8)]
  | 26 => [(true, 10, 7, 13), (true, 17, 14, 22), (true, 19, 16, 1), (false, 15, 14, 0), (false, 14, 23, 0), (false, 23, 27, 0), (false, 27, 16, 0), (false, 8, 25, 5)]
  | 27 => [(false, 16, 26, 0), (false, 26, 23, 0)]
  | _ => []

set_option maxHeartbeats 4000000 in
theorem ck : Chk 28 (rots T0) (rots T1) new del where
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
theorem fc : ∀ a < 28, fin (rots T0) (rots T1) a
    (if a = 0 then KH 26 14 18 15 23 27 (K0 (rots T0) (rots T1) 0) else K0 (rots T0) (rots T1) a) (os a) := by
  decide +kernel

lemma o0 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q+14) (ph q) (D q)) : fB (24*q+14) (ph q) (D q) (1) (18*q+4) = 24*q+14 := by
  have h : ph q 1 (18*q+3) = 24*q+14 := by
      have h := (l27 q (by omega)).1
      exact (congrArg (ph q 1) (by omega)).trans (h.trans (by omega))
  exact fv_ra B h (by omega) (by omega) (by omega)

lemma o1 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q+14) (ph q) (D q)) : fB (24*q+14) (ph q) (D q) (1) (18*q+10) = 24*q+18 := by
  have h : ph q 1 (18*q+9) = 24*q+18 := by
      have h := (l35 q (by omega)).1
      exact (congrArg (ph q 1) (by omega)).trans (h.trans (by omega))
  exact fv_ra B h (by omega) (by omega) (by omega)

lemma o2 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q+14) (ph q) (D q)) : fB (24*q+14) (ph q) (D q) (1) (24*q+17) = 18*q+6 := by
  have h : ph q 1 (24*q+17) = 18*q+5 := by
      have h := (l32 q (by omega)).2
      exact (congrArg (ph q 1) (by omega)).trans (h.trans (by omega))
  exact fv_ar B h (by omega) (by omega) (by omega)

lemma o3 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q+14) (ph q) (D q)) : fB (24*q+14) (ph q) (D q) (1) (24*q+18) = 18*q+8 := by
  have h : ph q 1 (24*q+18) = 18*q+7 := by
      have h := (l34 q (by omega)).2
      exact (congrArg (ph q 1) (by omega)).trans (h.trans (by omega))
  exact fv_ar B h (by omega) (by omega) (by omega)

lemma o4 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q+14) (ph q) (D q)) : fB (24*q+14) (ph q) (D q) (3) (6*q+4) = 18*q+13 := by
  have h : ph q 1 (6*q+1) = 18*q+10 := by
      have h := (l16 q (by omega)).2.2
      exact (congrArg (ph q 1) (by omega)).trans (h.trans (by omega))
  exact fv_rr B h (by omega) (by omega) (by omega)

lemma o5 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q+14) (ph q) (D q)) : fB (24*q+14) (ph q) (D q) (3) (18*q+13) = 6*q+5 := by
  have h : ph q 1 (18*q+10) = 6*q+2 := by
      have h := (l25 q (by omega)).1
      exact (congrArg (ph q 1) (by omega)).trans (h.trans (by omega))
  exact fv_rr B h (by omega) (by omega) (by omega)

lemma o6 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q+14) (ph q) (D q)) : fB (24*q+14) (ph q) (D q) (3) (24*q+17) = 18*q+8 := by
  have h : ph q 1 (24*q+17) = 18*q+5 := by
      have h := (l32 q (by omega)).2
      exact (congrArg (ph q 1) (by omega)).trans (h.trans (by omega))
  exact fv_ar B h (by omega) (by omega) (by omega)

lemma o7 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q+14) (ph q) (D q)) : fB (24*q+14) (ph q) (D q) (6) (6*q+7) = 12*q+4 := by
  have h : ph q 0 (6*q+1) = 12*q-2 := by
      have h := (l4 q (by omega) (3*q-3) (by omega)).2.1
      exact (congrArg (ph q 0) (by omega)).trans (h.trans (by omega))
  exact fv_rr B h (by omega) (by omega) (by omega)

lemma o8 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q+14) (ph q) (D q)) : fB (24*q+14) (ph q) (D q) (6) (12*q+4) = 12*q+12 := by
  have h : ph q 0 (12*q-2) = 12*q+6 := by
      have h := (l8 q (by omega)).2.2
      exact (congrArg (ph q 0) (by omega)).trans (h.trans (by omega))
  exact fv_rr B h (by omega) (by omega) (by omega)

lemma o9 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q+14) (ph q) (D q)) : fB (24*q+14) (ph q) (D q) (6) (18*q+15) = 24*q+14 := by
  have h : ph q 0 (18*q+9) = 24*q+14 := by
      have h := (l26 q (by omega)).1
      exact (congrArg (ph q 0) (by omega)).trans (h.trans (by omega))
  exact fv_ra B h (by omega) (by omega) (by omega)

lemma o10 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q+14) (ph q) (D q)) : fB (24*q+14) (ph q) (D q) (6*q-4) (6*q-1) = 24*q+15 := by
  have h : ph q 0 (3) = 24*q+15 := by
      have h := (l28 q (by omega)).1
      exact (congrArg (ph q 0) (by omega)).trans (h.trans (by omega))
  exact fv_ra B h (by omega) (by omega) (by omega)

lemma o11 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q+14) (ph q) (D q)) : fB (24*q+14) (ph q) (D q) (6*q-4) (18*q+6) = 18*q+4 := by
  have h : ph q 0 (12*q+10) = 12*q+8 := by
      have h := (l13 q (by omega)).2.1
      exact (congrArg (ph q 0) (by omega)).trans (h.trans (by omega))
  exact fv_rr B h (by omega) (by omega) (by omega)

lemma o12 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q+14) (ph q) (D q)) : fB (24*q+14) (ph q) (D q) (6*q-4) (24*q+16) = 6*q-1 := by
  have h : ph q 0 (24*q+16) = 3 := by
      have h := (l31 q (by omega)).2
      exact (congrArg (ph q 0) (by omega)).trans (h.trans (by omega))
  exact fv_ar B h (by omega) (by omega) (by omega)

lemma o13 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q+14) (ph q) (D q)) : fB (24*q+14) (ph q) (D q) (6*q-1) (18*q+4) = 18*q+6 := by
  have h : ph q 1 (12*q+5) = 12*q+7 := by
      have h := (l12 q (by omega)).2.2
      exact (congrArg (ph q 1) (by omega)).trans (h.trans (by omega))
  exact fv_rr B h (by omega) (by omega) (by omega)

lemma o14 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q+14) (ph q) (D q)) : fB (24*q+14) (ph q) (D q) (6*q) (6*q+5) = 24*q+16 := by
  have h : ph q 0 (5) = 24*q+16 := by
      have h := (l30 q (by omega)).1
      exact (congrArg (ph q 0) (by omega)).trans (h.trans (by omega))
  exact fv_ra B h (by omega) (by omega) (by omega)

lemma o15 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q+14) (ph q) (D q)) : fB (24*q+14) (ph q) (D q) (6*q) (18*q+9) = 24*q+13 := by
  have h : ph q 0 (12*q+9) = 18*q+13 := by
      have h := (l16 q (by omega)).1
      exact (congrArg (ph q 0) (by omega)).trans (h.trans (by omega))
  exact fv_rr B h (by omega) (by omega) (by omega)

lemma o16 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q+14) (ph q) (D q)) : fB (24*q+14) (ph q) (D q) (6*q) (24*q+17) = 6*q+5 := by
  have h : ph q 0 (24*q+17) = 5 := by
      have h := (l33 q (by omega)).2
      exact (congrArg (ph q 0) (by omega)).trans (h.trans (by omega))
  exact fv_ar B h (by omega) (by omega) (by omega)

lemma o17 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q+14) (ph q) (D q)) : fB (24*q+14) (ph q) (D q) (6*q+1) (24*q+13) = 18*q+9 := by
  have h : ph q 1 (18*q+12) = 12*q+8 := by
      have h := (l25 q (by omega)).2.2
      exact (congrArg (ph q 1) (by omega)).trans (h.trans (by omega))
  exact fv_rr B h (by omega) (by omega) (by omega)

lemma o18 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q+14) (ph q) (D q)) : fB (24*q+14) (ph q) (D q) (6*q+4) (12*q+13) = 24*q+17 := by
  have h : ph q 0 (6*q+9) = 24*q+17 := by
      have h := (l32 q (by omega)).1
      exact (congrArg (ph q 0) (by omega)).trans (h.trans (by omega))
  exact fv_ra B h (by omega) (by omega) (by omega)

lemma o19 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q+14) (ph q) (D q)) : fB (24*q+14) (ph q) (D q) (6*q+4) (24*q+17) = 6*q+9 := by
  have h : ph q 0 (24*q+17) = 5 := by
      have h := (l33 q (by omega)).2
      exact (congrArg (ph q 0) (by omega)).trans (h.trans (by omega))
  exact fv_ar B h (by omega) (by omega) (by omega)

lemma o20 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q+14) (ph q) (D q)) : fB (24*q+14) (ph q) (D q) (6*q+7) (12*q+12) = 24*q+15 := by
  have h : ph q 1 (6*q+5) = 24*q+15 := by
      have h := (l29 q (by omega)).1
      exact (congrArg (ph q 1) (by omega)).trans (h.trans (by omega))
  exact fv_ra B h (by omega) (by omega) (by omega)

lemma o21 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q+14) (ph q) (D q)) : fB (24*q+14) (ph q) (D q) (6*q+7) (24*q+14) = 12*q+12 := by
  have h : ph q 1 (24*q+14) = 6*q+5 := by
      have h := (l26 q (by omega)).2
      exact (congrArg (ph q 1) (by omega)).trans (h.trans (by omega))
  exact fv_ar B h (by omega) (by omega) (by omega)

lemma o22 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q+14) (ph q) (D q)) : fB (24*q+14) (ph q) (D q) (6*q+9) (12*q+13) = 18*q+14 := by
  have h : ph q 1 (6*q+4) = 12*q+5 := by
      have h := (l16 q (by omega)).2.1
      exact (congrArg (ph q 1) (by omega)).trans (h.trans (by omega))
  exact fv_rr B h (by omega) (by omega) (by omega)

lemma o23 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q+14) (ph q) (D q)) : fB (24*q+14) (ph q) (D q) (6*q+9) (18*q+15) = 12*q+13 := by
  have h : ph q 1 (12*q+6) = 6*q+4 := by
      have h := (l25 q (by omega)).2.1
      exact (congrArg (ph q 1) (by omega)).trans (h.trans (by omega))
  exact fv_rr B h (by omega) (by omega) (by omega)

lemma o24 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q+14) (ph q) (D q)) : fB (24*q+14) (ph q) (D q) (12*q+4) (24*q+14) = 18*q+15 := by
  have h : ph q 0 (24*q+14) = 6*q+11 := by
      have h := (l27 q (by omega)).2
      exact (congrArg (ph q 0) (by omega)).trans (h.trans (by omega))
  exact fv_ar B h (by omega) (by omega) (by omega)

lemma o25 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q+14) (ph q) (D q)) : fB (24*q+14) (ph q) (D q) (18*q+4) (24*q+13) = 24*q+17 := by
  have h : ph q 0 (6*q+9) = 24*q+17 := by
      have h := (l32 q (by omega)).1
      exact (congrArg (ph q 0) (by omega)).trans (h.trans (by omega))
  exact fv_ra B h (by omega) (by omega) (by omega)

lemma o26 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q+14) (ph q) (D q)) : fB (24*q+14) (ph q) (D q) (18*q+4) (24*q+17) = 18*q+9 := by
  have h : ph q 0 (24*q+17) = 5 := by
      have h := (l33 q (by omega)).2
      exact (congrArg (ph q 0) (by omega)).trans (h.trans (by omega))
  exact fv_ar B h (by omega) (by omega) (by omega)

lemma o27 (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q+14) (ph q) (D q)) : fB (24*q+14) (ph q) (D q) (18*q+8) (24*q+17) = 18*q+13 := by
  have h : ph q 0 (24*q+17) = 5 := by
      have h := (l33 q (by omega)).2
      exact (congrArg (ph q 0) (by omega)).trans (h.trans (by omega))
  exact fv_ar B h (by omega) (by omega) (by omega)

set_option maxHeartbeats 4000000 in
theorem hold (q : ℕ) (hq : 7 ≤ q) (B : Bas (24*q+14) (ph q) (D q)) : ∀ t ∈ T0, fB (24*q+14) (ph q) (D q) (L q t.1) (L q t.2.1) = L q t.2.2 :=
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
theorem hnew (q : ℕ) (hq : 7 ≤ q) : ∀ p ∈ new, ¬ GB (24*q+14) (L q p.1) (L q p.2) :=
  List.forall_mem_cons.2 ⟨show ¬ GB (24*q+14) (6*q) (6*q+1) by unfold GB; omega,
  List.forall_mem_cons.2 ⟨show ¬ GB (24*q+14) (6*q+1) (6*q) by unfold GB; omega,
  List.forall_mem_cons.2 ⟨show ¬ GB (24*q+14) (6*q+4) (6*q+5) by unfold GB; omega,
  List.forall_mem_cons.2 ⟨show ¬ GB (24*q+14) (6*q+5) (6*q+4) by unfold GB; omega,
  List.forall_mem_cons.2 ⟨show ¬ GB (24*q+14) (18*q+14) (18*q+15) by unfold GB; omega,
  List.forall_mem_cons.2 ⟨show ¬ GB (24*q+14) (18*q+15) (18*q+14) by unfold GB; omega,
  List.forall_mem_cons.2 ⟨show ¬ GB (24*q+14) (24*q+14) (24*q+15) by unfold GB; omega,
  List.forall_mem_cons.2 ⟨show ¬ GB (24*q+14) (24*q+14) (24*q+17) by unfold GB; omega,
  List.forall_mem_cons.2 ⟨show ¬ GB (24*q+14) (24*q+14) (24*q+18) by unfold GB; omega,
  List.forall_mem_cons.2 ⟨show ¬ GB (24*q+14) (24*q+15) (24*q+14) by unfold GB; omega,
  List.forall_mem_cons.2 ⟨show ¬ GB (24*q+14) (24*q+15) (24*q+16) by unfold GB; omega,
  List.forall_mem_cons.2 ⟨show ¬ GB (24*q+14) (24*q+16) (24*q+15) by unfold GB; omega,
  List.forall_mem_cons.2 ⟨show ¬ GB (24*q+14) (24*q+16) (24*q+17) by unfold GB; omega,
  List.forall_mem_cons.2 ⟨show ¬ GB (24*q+14) (24*q+17) (24*q+14) by unfold GB; omega,
  List.forall_mem_cons.2 ⟨show ¬ GB (24*q+14) (24*q+17) (24*q+16) by unfold GB; omega,
  List.forall_mem_cons.2 ⟨show ¬ GB (24*q+14) (24*q+17) (24*q+18) by unfold GB; omega,
  List.forall_mem_cons.2 ⟨show ¬ GB (24*q+14) (24*q+18) (24*q+14) by unfold GB; omega,
  List.forall_mem_cons.2 ⟨show ¬ GB (24*q+14) (24*q+18) (24*q+17) by unfold GB; omega,
  List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
theorem hL (q : ℕ) (hq : 7 ≤ q) : ∀ i, i + 1 < 28 → L q i < L q (i+1) := by
  intro i hi
  have : i < 27 := by omega
  interval_cases i
  · show 1 < 3; omega
  · show 3 < 6; omega
  · show 6 < 6*q-4; omega
  · show 6*q-4 < 6*q-1; omega
  · show 6*q-1 < 6*q; omega
  · show 6*q < 6*q+1; omega
  · show 6*q+1 < 6*q+4; omega
  · show 6*q+4 < 6*q+5; omega
  · show 6*q+5 < 6*q+7; omega
  · show 6*q+7 < 6*q+9; omega
  · show 6*q+9 < 12*q+4; omega
  · show 12*q+4 < 12*q+12; omega
  · show 12*q+12 < 12*q+13; omega
  · show 12*q+13 < 18*q+4; omega
  · show 18*q+4 < 18*q+6; omega
  · show 18*q+6 < 18*q+8; omega
  · show 18*q+8 < 18*q+9; omega
  · show 18*q+9 < 18*q+10; omega
  · show 18*q+10 < 18*q+13; omega
  · show 18*q+13 < 18*q+14; omega
  · show 18*q+14 < 18*q+15; omega
  · show 18*q+15 < 24*q+13; omega
  · show 24*q+13 < 24*q+14; omega
  · show 24*q+14 < 24*q+15; omega
  · show 24*q+15 < 24*q+16; omega
  · show 24*q+16 < 24*q+17; omega
  · show 24*q+17 < 24*q+18; omega

def pos (q x : ℕ) : ℕ :=
  if 6*q+1 ≤ x ∧ x ≤ 6*q+4 then 0 + (x - (6*q+1))
  else if x = 24*q+17 then 4
  else if x = 24*q+15 then 5
  else if x = 24*q+18 then 6
  else if x = 24*q+16 then 7
  else if x = 24*q+14 then 8
  else if 18*q+15 ≤ x ∧ x ≤ 24*q+13 then 9 + (x - (18*q+15))
  else if 0 ≤ x ∧ x ≤ 6*q then 6*q+8 + (x - (0))
  else if 6*q+5 ≤ x ∧ x ≤ 18*q+14 then 12*q+9 + (x - (6*q+5))
  else x

lemma pos_e0 (q : ℕ) (hq : 7 ≤ q) (x : ℕ) (h : 6*q+1 ≤ x ∧ x ≤ 6*q+4) : pos q x = 0 + (x - (6*q+1)) := by
  unfold pos
  rw [if_pos (by omega)]

lemma pos_e1 (q : ℕ) (hq : 7 ≤ q) (x : ℕ) (h : x = 24*q+17) : pos q x = 4 := by
  unfold pos
  iterate 1 rw [if_neg (by omega)]
  rw [if_pos (by omega)]

lemma pos_e2 (q : ℕ) (hq : 7 ≤ q) (x : ℕ) (h : x = 24*q+15) : pos q x = 5 := by
  unfold pos
  iterate 2 rw [if_neg (by omega)]
  rw [if_pos (by omega)]

lemma pos_e3 (q : ℕ) (hq : 7 ≤ q) (x : ℕ) (h : x = 24*q+18) : pos q x = 6 := by
  unfold pos
  iterate 3 rw [if_neg (by omega)]
  rw [if_pos (by omega)]

lemma pos_e4 (q : ℕ) (hq : 7 ≤ q) (x : ℕ) (h : x = 24*q+16) : pos q x = 7 := by
  unfold pos
  iterate 4 rw [if_neg (by omega)]
  rw [if_pos (by omega)]

lemma pos_e5 (q : ℕ) (hq : 7 ≤ q) (x : ℕ) (h : x = 24*q+14) : pos q x = 8 := by
  unfold pos
  iterate 5 rw [if_neg (by omega)]
  rw [if_pos (by omega)]

lemma pos_e6 (q : ℕ) (hq : 7 ≤ q) (x : ℕ) (h : 18*q+15 ≤ x ∧ x ≤ 24*q+13) : pos q x = 9 + (x - (18*q+15)) := by
  unfold pos
  iterate 6 rw [if_neg (by omega)]
  rw [if_pos (by omega)]

lemma pos_e7 (q : ℕ) (hq : 7 ≤ q) (x : ℕ) (h : 0 ≤ x ∧ x ≤ 6*q) : pos q x = 6*q+8 + (x - (0)) := by
  unfold pos
  iterate 7 rw [if_neg (by omega)]
  rw [if_pos (by omega)]

lemma pos_e8 (q : ℕ) (hq : 7 ≤ q) (x : ℕ) (h : 6*q+5 ≤ x ∧ x ≤ 18*q+14) : pos q x = 12*q+9 + (x - (6*q+5)) := by
  unfold pos
  iterate 8 rw [if_neg (by omega)]
  rw [if_pos (by omega)]

lemma pos_c (q : ℕ) (hq : 7 ≤ q) (x : ℕ) (hx : x < 24*q+19) :
    (6*q+1 ≤ x ∧ x ≤ 6*q+4 ∧ pos q x + (6*q+1) = 0 + x) ∨
    (x = 24*q+17 ∧ pos q x = 4) ∨
    (x = 24*q+15 ∧ pos q x = 5) ∨
    (x = 24*q+18 ∧ pos q x = 6) ∨
    (x = 24*q+16 ∧ pos q x = 7) ∨
    (x = 24*q+14 ∧ pos q x = 8) ∨
    (18*q+15 ≤ x ∧ x ≤ 24*q+13 ∧ pos q x + (18*q+15) = 9 + x) ∨
    (0 ≤ x ∧ x ≤ 6*q ∧ pos q x + (0) = 6*q+8 + x) ∨
    (6*q+5 ≤ x ∧ x ≤ 18*q+14 ∧ pos q x + (6*q+5) = 12*q+9 + x) := by
  rcases (show (6*q+1 ≤ x ∧ x ≤ 6*q+4) ∨ (x = 24*q+17) ∨ (x = 24*q+15) ∨ (x = 24*q+18) ∨ (x = 24*q+16) ∨ (x = 24*q+14) ∨ (18*q+15 ≤ x ∧ x ≤ 24*q+13) ∨ (0 ≤ x ∧ x ≤ 6*q) ∨ (6*q+5 ≤ x ∧ x ≤ 18*q+14) by omega) with h | h | h | h | h | h | h | h | h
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

lemma pos_lt (q : ℕ) (hq : 7 ≤ q) : ∀ v < 24*q+19, pos q v < 24*q+19 := by
  intro v hv; rcases pos_c q hq v hv with c | c | c | c | c | c | c | c | c <;> omega

lemma pos_inj (q : ℕ) (hq : 7 ≤ q) : ∀ v < 24*q+19, ∀ u < 24*q+19, pos q v = pos q u → v = u := by
  intro v hv u hu; rcases pos_c q hq v hv with c | c | c | c | c | c | c | c | c <;> rcases pos_c q hq u hu with c' | c' | c' | c' | c' | c' | c' | c' | c' <;> omega

def NewP (q v u : ℕ) : Prop :=
  (v = 6*q ∧ u = 6*q+1) ∨ (v = 6*q+1 ∧ u = 6*q) ∨ (v = 6*q+4 ∧ u = 6*q+5) ∨ (v = 6*q+5 ∧ u = 6*q+4) ∨ (v = 18*q+14 ∧ u = 18*q+15) ∨ (v = 18*q+15 ∧ u = 18*q+14) ∨ (v = 24*q+14 ∧ u = 24*q+15) ∨ (v = 24*q+14 ∧ u = 24*q+17) ∨ (v = 24*q+14 ∧ u = 24*q+18) ∨ (v = 24*q+15 ∧ u = 24*q+14) ∨ (v = 24*q+15 ∧ u = 24*q+16) ∨ (v = 24*q+16 ∧ u = 24*q+15) ∨ (v = 24*q+16 ∧ u = 24*q+17) ∨ (v = 24*q+17 ∧ u = 24*q+14) ∨ (v = 24*q+17 ∧ u = 24*q+16) ∨ (v = 24*q+17 ∧ u = 24*q+18) ∨ (v = 24*q+18 ∧ u = 24*q+14) ∨ (v = 24*q+18 ∧ u = 24*q+17)

def DelP (q v u : ℕ) : Prop :=
  (v = 6*q ∧ u = 6*q+5) ∨ (v = 6*q+4 ∧ u = 24*q+17) ∨ (v = 6*q+5 ∧ u = 6*q) ∨ (v = 18*q+15 ∧ u = 24*q+14) ∨ (v = 24*q+14 ∧ u = 18*q+15) ∨ (v = 24*q+17 ∧ u = 6*q+4)

set_option maxHeartbeats 4000000 in
lemma adj1 (q : ℕ) (hq : 7 ≤ q) : ∀ v < 24*q+19, ∀ u < 24*q+19, ((GB (24*q+14) v u ∧ ¬ DelP q v u) ∨ NewP q v u) ↔
    (pos q v ≠ pos q u ∧ pos q v + 1 ≠ pos q u ∧ pos q u + 1 ≠ pos q v) := by
  intro v hv u hu
  rcases pos_c q hq v hv with c | c | c | c | c | c | c | c | c <;> rcases pos_c q hq u hu with c' | c' | c' | c' | c' | c' | c' | c' | c'
  · exact iffA (by unfold NewP; rintro (h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h) <;> first | contradiction | omega) (by unfold DelP; rintro (h | h | h | h | h | h) <;> first | contradiction | omega) (by unfold GB; omega)
  · by_cases hD1 : (v = 6*q+4 ∧ u = 24*q+17)
    · exact iffD (Or.inr (Or.inl ⟨by omega, by omega⟩)) (by unfold NewP; rintro (h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h) <;> first | contradiction | omega) (by omega)
    exact iffA (by unfold NewP; rintro (h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h) <;> first | contradiction | omega) (by unfold DelP; rintro (h | h | h | h | h | h) <;> first | contradiction | omega) (by unfold GB; omega)
  · exact iffA (by unfold NewP; rintro (h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h) <;> first | contradiction | omega) (by unfold DelP; rintro (h | h | h | h | h | h) <;> first | contradiction | omega) (by unfold GB; omega)
  · exact iffA (by unfold NewP; rintro (h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h) <;> first | contradiction | omega) (by unfold DelP; rintro (h | h | h | h | h | h) <;> first | contradiction | omega) (by unfold GB; omega)
  · exact iffA (by unfold NewP; rintro (h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h) <;> first | contradiction | omega) (by unfold DelP; rintro (h | h | h | h | h | h) <;> first | contradiction | omega) (by unfold GB; omega)
  · exact iffA (by unfold NewP; rintro (h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h) <;> first | contradiction | omega) (by unfold DelP; rintro (h | h | h | h | h | h) <;> first | contradiction | omega) (by unfold GB; omega)
  · exact iffA (by unfold NewP; rintro (h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h) <;> first | contradiction | omega) (by unfold DelP; rintro (h | h | h | h | h | h) <;> first | contradiction | omega) (by unfold GB; omega)
  · by_cases hN1 : (v = 6*q+1 ∧ u = 6*q)
    · exact iffN (Or.inr (Or.inl ⟨by omega, by omega⟩)) (by omega)
    exact iffA (by unfold NewP; rintro (h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h) <;> first | contradiction | omega) (by unfold DelP; rintro (h | h | h | h | h | h) <;> first | contradiction | omega) (by unfold GB; omega)
  · by_cases hN2 : (v = 6*q+4 ∧ u = 6*q+5)
    · exact iffN (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))) (by omega)
    exact iffA (by unfold NewP; rintro (h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h) <;> first | contradiction | omega) (by unfold DelP; rintro (h | h | h | h | h | h) <;> first | contradiction | omega) (by unfold GB; omega)
  · by_cases hD5 : (v = 24*q+17 ∧ u = 6*q+4)
    · exact iffD (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨by omega, by omega⟩)))))) (by unfold NewP; rintro (h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h) <;> first | contradiction | omega) (by omega)
    exact iffA (by unfold NewP; rintro (h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h) <;> first | contradiction | omega) (by unfold DelP; rintro (h | h | h | h | h | h) <;> first | contradiction | omega) (by unfold GB; omega)
  · exact iffA (by unfold NewP; rintro (h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h) <;> first | contradiction | omega) (by unfold DelP; rintro (h | h | h | h | h | h) <;> first | contradiction | omega) (by unfold GB; omega)
  · exact iffA (by unfold NewP; rintro (h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h) <;> first | contradiction | omega) (by unfold DelP; rintro (h | h | h | h | h | h) <;> first | contradiction | omega) (by unfold GB; omega)
  · by_cases hN15 : (v = 24*q+17 ∧ u = 24*q+18)
    · exact iffN (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))))))))))))))) (by omega)
    exact iffA (by unfold NewP; rintro (h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h) <;> first | contradiction | omega) (by unfold DelP; rintro (h | h | h | h | h | h) <;> first | contradiction | omega) (by unfold GB; omega)
  · by_cases hN14 : (v = 24*q+17 ∧ u = 24*q+16)
    · exact iffN (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))))))))))))))) (by omega)
    exact iffA (by unfold NewP; rintro (h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h) <;> first | contradiction | omega) (by unfold DelP; rintro (h | h | h | h | h | h) <;> first | contradiction | omega) (by unfold GB; omega)
  · by_cases hN13 : (v = 24*q+17 ∧ u = 24*q+14)
    · exact iffN (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))))))))))))) (by omega)
    exact iffA (by unfold NewP; rintro (h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h) <;> first | contradiction | omega) (by unfold DelP; rintro (h | h | h | h | h | h) <;> first | contradiction | omega) (by unfold GB; omega)
  · exact iffA (by unfold NewP; rintro (h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h) <;> first | contradiction | omega) (by unfold DelP; rintro (h | h | h | h | h | h) <;> first | contradiction | omega) (by unfold GB; omega)
  · exact iffA (by unfold NewP; rintro (h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h) <;> first | contradiction | omega) (by unfold DelP; rintro (h | h | h | h | h | h) <;> first | contradiction | omega) (by unfold GB; omega)
  · exact iffA (by unfold NewP; rintro (h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h) <;> first | contradiction | omega) (by unfold DelP; rintro (h | h | h | h | h | h) <;> first | contradiction | omega) (by unfold GB; omega)
  · exact iffA (by unfold NewP; rintro (h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h) <;> first | contradiction | omega) (by unfold DelP; rintro (h | h | h | h | h | h) <;> first | contradiction | omega) (by unfold GB; omega)
  · exact iffA (by unfold NewP; rintro (h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h) <;> first | contradiction | omega) (by unfold DelP; rintro (h | h | h | h | h | h) <;> first | contradiction | omega) (by unfold GB; omega)
  · exact iffA (by unfold NewP; rintro (h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h) <;> first | contradiction | omega) (by unfold DelP; rintro (h | h | h | h | h | h) <;> first | contradiction | omega) (by unfold GB; omega)
  · exact iffA (by unfold NewP; rintro (h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h) <;> first | contradiction | omega) (by unfold DelP; rintro (h | h | h | h | h | h) <;> first | contradiction | omega) (by unfold GB; omega)
  · by_cases hN10 : (v = 24*q+15 ∧ u = 24*q+16)
    · exact iffN (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))))))))))) (by omega)
    exact iffA (by unfold NewP; rintro (h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h) <;> first | contradiction | omega) (by unfold DelP; rintro (h | h | h | h | h | h) <;> first | contradiction | omega) (by unfold GB; omega)
  · by_cases hN9 : (v = 24*q+15 ∧ u = 24*q+14)
    · exact iffN (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))))))))) (by omega)
    exact iffA (by unfold NewP; rintro (h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h) <;> first | contradiction | omega) (by unfold DelP; rintro (h | h | h | h | h | h) <;> first | contradiction | omega) (by unfold GB; omega)
  · exact iffA (by unfold NewP; rintro (h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h) <;> first | contradiction | omega) (by unfold DelP; rintro (h | h | h | h | h | h) <;> first | contradiction | omega) (by unfold GB; omega)
  · exact iffA (by unfold NewP; rintro (h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h) <;> first | contradiction | omega) (by unfold DelP; rintro (h | h | h | h | h | h) <;> first | contradiction | omega) (by unfold GB; omega)
  · exact iffA (by unfold NewP; rintro (h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h) <;> first | contradiction | omega) (by unfold DelP; rintro (h | h | h | h | h | h) <;> first | contradiction | omega) (by unfold GB; omega)
  · exact iffA (by unfold NewP; rintro (h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h) <;> first | contradiction | omega) (by unfold DelP; rintro (h | h | h | h | h | h) <;> first | contradiction | omega) (by unfold GB; omega)
  · by_cases hN17 : (v = 24*q+18 ∧ u = 24*q+17)
    · exact iffN (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨by omega, by omega⟩)))))))))))))))))) (by omega)
    exact iffA (by unfold NewP; rintro (h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h) <;> first | contradiction | omega) (by unfold DelP; rintro (h | h | h | h | h | h) <;> first | contradiction | omega) (by unfold GB; omega)
  · exact iffA (by unfold NewP; rintro (h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h) <;> first | contradiction | omega) (by unfold DelP; rintro (h | h | h | h | h | h) <;> first | contradiction | omega) (by unfold GB; omega)
  · exact iffA (by unfold NewP; rintro (h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h) <;> first | contradiction | omega) (by unfold DelP; rintro (h | h | h | h | h | h) <;> first | contradiction | omega) (by unfold GB; omega)
  · exact iffA (by unfold NewP; rintro (h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h) <;> first | contradiction | omega) (by unfold DelP; rintro (h | h | h | h | h | h) <;> first | contradiction | omega) (by unfold GB; omega)
  · by_cases hN16 : (v = 24*q+18 ∧ u = 24*q+14)
    · exact iffN (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))))))))))))))))) (by omega)
    exact iffA (by unfold NewP; rintro (h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h) <;> first | contradiction | omega) (by unfold DelP; rintro (h | h | h | h | h | h) <;> first | contradiction | omega) (by unfold GB; omega)
  · exact iffA (by unfold NewP; rintro (h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h) <;> first | contradiction | omega) (by unfold DelP; rintro (h | h | h | h | h | h) <;> first | contradiction | omega) (by unfold GB; omega)
  · exact iffA (by unfold NewP; rintro (h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h) <;> first | contradiction | omega) (by unfold DelP; rintro (h | h | h | h | h | h) <;> first | contradiction | omega) (by unfold GB; omega)
  · exact iffA (by unfold NewP; rintro (h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h) <;> first | contradiction | omega) (by unfold DelP; rintro (h | h | h | h | h | h) <;> first | contradiction | omega) (by unfold GB; omega)
  · exact iffA (by unfold NewP; rintro (h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h) <;> first | contradiction | omega) (by unfold DelP; rintro (h | h | h | h | h | h) <;> first | contradiction | omega) (by unfold GB; omega)
  · by_cases hN12 : (v = 24*q+16 ∧ u = 24*q+17)
    · exact iffN (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))))))))))))) (by omega)
    exact iffA (by unfold NewP; rintro (h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h) <;> first | contradiction | omega) (by unfold DelP; rintro (h | h | h | h | h | h) <;> first | contradiction | omega) (by unfold GB; omega)
  · by_cases hN11 : (v = 24*q+16 ∧ u = 24*q+15)
    · exact iffN (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))))))))))) (by omega)
    exact iffA (by unfold NewP; rintro (h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h) <;> first | contradiction | omega) (by unfold DelP; rintro (h | h | h | h | h | h) <;> first | contradiction | omega) (by unfold GB; omega)
  · exact iffA (by unfold NewP; rintro (h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h) <;> first | contradiction | omega) (by unfold DelP; rintro (h | h | h | h | h | h) <;> first | contradiction | omega) (by unfold GB; omega)
  · exact iffA (by unfold NewP; rintro (h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h) <;> first | contradiction | omega) (by unfold DelP; rintro (h | h | h | h | h | h) <;> first | contradiction | omega) (by unfold GB; omega)
  · exact iffA (by unfold NewP; rintro (h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h) <;> first | contradiction | omega) (by unfold DelP; rintro (h | h | h | h | h | h) <;> first | contradiction | omega) (by unfold GB; omega)
  · exact iffA (by unfold NewP; rintro (h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h) <;> first | contradiction | omega) (by unfold DelP; rintro (h | h | h | h | h | h) <;> first | contradiction | omega) (by unfold GB; omega)
  · exact iffA (by unfold NewP; rintro (h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h) <;> first | contradiction | omega) (by unfold DelP; rintro (h | h | h | h | h | h) <;> first | contradiction | omega) (by unfold GB; omega)
  · exact iffA (by unfold NewP; rintro (h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h) <;> first | contradiction | omega) (by unfold DelP; rintro (h | h | h | h | h | h) <;> first | contradiction | omega) (by unfold GB; omega)
  · exact iffA (by unfold NewP; rintro (h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h) <;> first | contradiction | omega) (by unfold DelP; rintro (h | h | h | h | h | h) <;> first | contradiction | omega) (by unfold GB; omega)
  · by_cases hN7 : (v = 24*q+14 ∧ u = 24*q+17)
    · exact iffN (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))))))) (by omega)
    exact iffA (by unfold NewP; rintro (h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h) <;> first | contradiction | omega) (by unfold DelP; rintro (h | h | h | h | h | h) <;> first | contradiction | omega) (by unfold GB; omega)
  · by_cases hN6 : (v = 24*q+14 ∧ u = 24*q+15)
    · exact iffN (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))))))) (by omega)
    exact iffA (by unfold NewP; rintro (h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h) <;> first | contradiction | omega) (by unfold DelP; rintro (h | h | h | h | h | h) <;> first | contradiction | omega) (by unfold GB; omega)
  · by_cases hN8 : (v = 24*q+14 ∧ u = 24*q+18)
    · exact iffN (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))))))))) (by omega)
    exact iffA (by unfold NewP; rintro (h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h) <;> first | contradiction | omega) (by unfold DelP; rintro (h | h | h | h | h | h) <;> first | contradiction | omega) (by unfold GB; omega)
  · exact iffA (by unfold NewP; rintro (h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h) <;> first | contradiction | omega) (by unfold DelP; rintro (h | h | h | h | h | h) <;> first | contradiction | omega) (by unfold GB; omega)
  · exact iffA (by unfold NewP; rintro (h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h) <;> first | contradiction | omega) (by unfold DelP; rintro (h | h | h | h | h | h) <;> first | contradiction | omega) (by unfold GB; omega)
  · by_cases hD4 : (v = 24*q+14 ∧ u = 18*q+15)
    · exact iffD (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))))) (by unfold NewP; rintro (h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h) <;> first | contradiction | omega) (by omega)
    exact iffA (by unfold NewP; rintro (h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h) <;> first | contradiction | omega) (by unfold DelP; rintro (h | h | h | h | h | h) <;> first | contradiction | omega) (by unfold GB; omega)
  · exact iffA (by unfold NewP; rintro (h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h) <;> first | contradiction | omega) (by unfold DelP; rintro (h | h | h | h | h | h) <;> first | contradiction | omega) (by unfold GB; omega)
  · exact iffA (by unfold NewP; rintro (h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h) <;> first | contradiction | omega) (by unfold DelP; rintro (h | h | h | h | h | h) <;> first | contradiction | omega) (by unfold GB; omega)
  · exact iffA (by unfold NewP; rintro (h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h) <;> first | contradiction | omega) (by unfold DelP; rintro (h | h | h | h | h | h) <;> first | contradiction | omega) (by unfold GB; omega)
  · exact iffA (by unfold NewP; rintro (h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h) <;> first | contradiction | omega) (by unfold DelP; rintro (h | h | h | h | h | h) <;> first | contradiction | omega) (by unfold GB; omega)
  · exact iffA (by unfold NewP; rintro (h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h) <;> first | contradiction | omega) (by unfold DelP; rintro (h | h | h | h | h | h) <;> first | contradiction | omega) (by unfold GB; omega)
  · exact iffA (by unfold NewP; rintro (h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h) <;> first | contradiction | omega) (by unfold DelP; rintro (h | h | h | h | h | h) <;> first | contradiction | omega) (by unfold GB; omega)
  · exact iffA (by unfold NewP; rintro (h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h) <;> first | contradiction | omega) (by unfold DelP; rintro (h | h | h | h | h | h) <;> first | contradiction | omega) (by unfold GB; omega)
  · by_cases hD3 : (v = 18*q+15 ∧ u = 24*q+14)
    · exact iffD (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))) (by unfold NewP; rintro (h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h) <;> first | contradiction | omega) (by omega)
    exact iffA (by unfold NewP; rintro (h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h) <;> first | contradiction | omega) (by unfold DelP; rintro (h | h | h | h | h | h) <;> first | contradiction | omega) (by unfold GB; omega)
  · exact iffA (by unfold NewP; rintro (h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h) <;> first | contradiction | omega) (by unfold DelP; rintro (h | h | h | h | h | h) <;> first | contradiction | omega) (by unfold GB; omega)
  · exact iffA (by unfold NewP; rintro (h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h) <;> first | contradiction | omega) (by unfold DelP; rintro (h | h | h | h | h | h) <;> first | contradiction | omega) (by unfold GB; omega)
  · by_cases hN5 : (v = 18*q+15 ∧ u = 18*q+14)
    · exact iffN (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))))) (by omega)
    exact iffA (by unfold NewP; rintro (h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h) <;> first | contradiction | omega) (by unfold DelP; rintro (h | h | h | h | h | h) <;> first | contradiction | omega) (by unfold GB; omega)
  · by_cases hN0 : (v = 6*q ∧ u = 6*q+1)
    · exact iffN (Or.inl ⟨by omega, by omega⟩) (by omega)
    exact iffA (by unfold NewP; rintro (h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h) <;> first | contradiction | omega) (by unfold DelP; rintro (h | h | h | h | h | h) <;> first | contradiction | omega) (by unfold GB; omega)
  · exact iffA (by unfold NewP; rintro (h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h) <;> first | contradiction | omega) (by unfold DelP; rintro (h | h | h | h | h | h) <;> first | contradiction | omega) (by unfold GB; omega)
  · exact iffA (by unfold NewP; rintro (h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h) <;> first | contradiction | omega) (by unfold DelP; rintro (h | h | h | h | h | h) <;> first | contradiction | omega) (by unfold GB; omega)
  · exact iffA (by unfold NewP; rintro (h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h) <;> first | contradiction | omega) (by unfold DelP; rintro (h | h | h | h | h | h) <;> first | contradiction | omega) (by unfold GB; omega)
  · exact iffA (by unfold NewP; rintro (h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h) <;> first | contradiction | omega) (by unfold DelP; rintro (h | h | h | h | h | h) <;> first | contradiction | omega) (by unfold GB; omega)
  · exact iffA (by unfold NewP; rintro (h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h) <;> first | contradiction | omega) (by unfold DelP; rintro (h | h | h | h | h | h) <;> first | contradiction | omega) (by unfold GB; omega)
  · exact iffA (by unfold NewP; rintro (h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h) <;> first | contradiction | omega) (by unfold DelP; rintro (h | h | h | h | h | h) <;> first | contradiction | omega) (by unfold GB; omega)
  · exact iffA (by unfold NewP; rintro (h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h) <;> first | contradiction | omega) (by unfold DelP; rintro (h | h | h | h | h | h) <;> first | contradiction | omega) (by unfold GB; omega)
  · by_cases hD0 : (v = 6*q ∧ u = 6*q+5)
    · exact iffD (Or.inl ⟨by omega, by omega⟩) (by unfold NewP; rintro (h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h) <;> first | contradiction | omega) (by omega)
    exact iffA (by unfold NewP; rintro (h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h) <;> first | contradiction | omega) (by unfold DelP; rintro (h | h | h | h | h | h) <;> first | contradiction | omega) (by unfold GB; omega)
  · by_cases hN3 : (v = 6*q+5 ∧ u = 6*q+4)
    · exact iffN (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))) (by omega)
    exact iffA (by unfold NewP; rintro (h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h) <;> first | contradiction | omega) (by unfold DelP; rintro (h | h | h | h | h | h) <;> first | contradiction | omega) (by unfold GB; omega)
  · exact iffA (by unfold NewP; rintro (h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h) <;> first | contradiction | omega) (by unfold DelP; rintro (h | h | h | h | h | h) <;> first | contradiction | omega) (by unfold GB; omega)
  · exact iffA (by unfold NewP; rintro (h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h) <;> first | contradiction | omega) (by unfold DelP; rintro (h | h | h | h | h | h) <;> first | contradiction | omega) (by unfold GB; omega)
  · exact iffA (by unfold NewP; rintro (h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h) <;> first | contradiction | omega) (by unfold DelP; rintro (h | h | h | h | h | h) <;> first | contradiction | omega) (by unfold GB; omega)
  · exact iffA (by unfold NewP; rintro (h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h) <;> first | contradiction | omega) (by unfold DelP; rintro (h | h | h | h | h | h) <;> first | contradiction | omega) (by unfold GB; omega)
  · exact iffA (by unfold NewP; rintro (h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h) <;> first | contradiction | omega) (by unfold DelP; rintro (h | h | h | h | h | h) <;> first | contradiction | omega) (by unfold GB; omega)
  · by_cases hN4 : (v = 18*q+14 ∧ u = 18*q+15)
    · exact iffN (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))))) (by omega)
    exact iffA (by unfold NewP; rintro (h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h) <;> first | contradiction | omega) (by unfold DelP; rintro (h | h | h | h | h | h) <;> first | contradiction | omega) (by unfold GB; omega)
  · by_cases hD2 : (v = 6*q+5 ∧ u = 6*q)
    · exact iffD (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))) (by unfold NewP; rintro (h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h) <;> first | contradiction | omega) (by omega)
    exact iffA (by unfold NewP; rintro (h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h) <;> first | contradiction | omega) (by unfold DelP; rintro (h | h | h | h | h | h) <;> first | contradiction | omega) (by unfold GB; omega)
  · exact iffA (by unfold NewP; rintro (h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h) <;> first | contradiction | omega) (by unfold DelP; rintro (h | h | h | h | h | h) <;> first | contradiction | omega) (by unfold GB; omega)

lemma hadj (q : ℕ) (hq : 7 ≤ q) : ∀ v < 24*q+19, ∀ u < 24*q+19, (((GB (24*q+14) v u ∧ ∀ p ∈ del, ¬ (v = L q p.1 ∧ u = L q p.2)) ∨
      ∃ p ∈ new, v = L q p.1 ∧ u = L q p.2) ↔ (pos q v ≠ pos q u ∧ pos q v + 1 ≠ pos q u ∧ pos q u + 1 ≠ pos q v)) := by
  intro v hv u hu
  rw [← adj1 q hq v hv u hu]
  simp only [del, new, NewP, DelP, not_or, List.forall_mem_cons, List.exists_mem_cons_iff, List.not_mem_nil, false_and, exists_false, or_false,
    IsEmpty.forall_iff, implies_true, and_true, L]

set_option maxHeartbeats 4000000 in
theorem result (q : ℕ) (hq : 7 ≤ q) : ∃ τ : Fin (24*q+14+5) → Perm (Fin (24*q+14+5)),
    TriRot (fun i j => i ≠ j ∧ i.val + 1 ≠ j.val ∧ j.val + 1 ≠ i.val) τ := by
  have B := bas q (by omega)
  refine asm B 28 (L q) (by omega) (hL q hq) (show 24*q+18 < 24*q+14 + 5 by omega) T0 T1 new del ck (hold q hq B) (hnew q hq)
    0 26 14 18 15 23 27 (by omega) (show 1 < 24*q+14 by omega) (by decide +kernel) (by decide)
    (24*q+17) (18*q+3) (18*q+9) (18*q+5) (24*q+14) (24*q+18) ?_ (by unfold dom; omega) (by unfold dom; omega) (by omega)
    ?_ os fc (pos q) (pos_lt q hq) (pos_inj q hq) (hadj q hq)
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · show 24*q+17 = dc (24*q+14) (1) _; unfold dc up; split_ifs <;> omega
    · show 18*q+4 = dc (24*q+14) (1) _; unfold dc up; split_ifs <;> omega
    · show 18*q+10 = dc (24*q+14) (1) _; unfold dc up; split_ifs <;> omega
    · show 18*q+6 = dc (24*q+14) (1) _; unfold dc up; split_ifs <;> omega
    · show 24*q+14 = dc (24*q+14) (1) _; unfold dc up; split_ifs <;> omega
    · show 24*q+18 = dc (24*q+14) (1) _; unfold dc up; split_ifs <;> omega
  · intro R hR st r1 r2 r3
    exact connH q (by omega) R hR st r1 r2 r3

end CycNineteen.B
end

section
open Equiv
namespace CycNineteen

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

end CycNineteen
end

namespace CycNineteen
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem tri_43 : ∃ τ : Fin 43 → Equiv.Perm (Fin 43), TriRot (fun i j => i ≠ j ∧ i.val + 1 ≠ j.val ∧ j.val + 1 ≠ i.val) τ :=
  CycNineteen.pathRows 43 [0xf19141b03080c20291c1e111a1f0213060a27210e0b04050907180d1d251623241710122a221528260000,0x2610180f070d051e25081a2a1b110a14210c1f292422270b0623042809030e121516191c20171d13000000,0x60a0f1f00201e262a171d150924160c221b110b0d07212325041312141a10270e0529180819280000001c,0x170f00142a1d1a27200712220b050e292313060828091101181c1e150c211b2519101f16240a0000000d26,0x250702082213262a1d15290d270124210f280a1e1f0017061a160c19120b09181c200e231b000000111014,0x28120d0717102711001e180f201b22150b0208012a0e1f260a1a210c1619251c031423290000001d092413,0x1b100d0a1e030e0927010815171f0426201d110f232421160c29250b1c222814190200000013182a121a,0x1a05240b1e2810040d19091c1418011713120220030c0f1b00220e162a0a1f1d2523000000272921152611,0x150222240b232905190a140316120c0f1d010d101c1b261a1e0e00130420282a110000001f182717062125,0x210b25131b170d071629041d1c281a19240614000126052a1018031123270f1f0000002022020c151e0e12,0xe170c150f07001427241316112504282003101f1a01061d23081b22021e2a000000210d26121805291c19,0x81106021203220018102a09280705231f14041b2519201601211d1c240f0000002926270e1a0d1e171315,0xa2508182905201d062a270712211303161f231400171a22261e02090100000028041c15110f100e1b1924,0x1d1e110914001715260308290a1a06120205212a201323101c1b190b000000040724182227281f0116250f,0x71326201d1f0b0917121b272500142218212919051a021e04242800000003062a0111102315081c0a0c16,0x131d0119200611250a23242117220b181e04151c07031208020900000000050d260c1b14161f1a2928272a,0x20060e1a1c1914161e052623030b150a2a0d00221d1f1b02270000000713042118121724282501090c2908,0x1922161c211a0e01070b251b0c13030d0526091504202a2700000024082806291e0f0a0017230214181d1f,0x1f151a100c02180a2416172808270d2a0422032306251c0000000914211b1e2605001d1901290e200f0b07,0x921171105181f020c0616260e0a2307081e22240b280000001d0d2a29151c0120270f1a0400251910031b,0x11161d010821060d1f020b05292a12100c251a04220000000f0324071c2617192318201e0a0900270e1b28,0x241a132509121d0601281110222619080e0b200c0000000d29171c180523070027032a021e1b210f1f0a04,0x526032a190b0118141d0d04241008250a271b00000029202128230600021a131f221e0f120e11071c090c,0xd011f231a1c13121000070a04190f0b270e000000110c282006081e222415022925031b1d26142a210509,0x1e0e21001f291c0c130d150126062a1614000000230f092524020a1b1a0827220411051d03200b12072810,0x232404161114281f120e060c13201e020000001d261c0b03072a252717100115001b2221090d0f0a050829,0x101f23170622090302010a0b0f08210000000e260c29180728252704151d1405161c132a001112240d201e,0x12030a2224162a0b0e0428252123000000090f07180501000d1f14082011021710261513291d060c191e27,0x18232029282a0413051a2206190000000915242502100e0c142726170312080f011e161f0d0b0a11000721,0x14270912150a021b0f0c1900000000050d1707062124281108011629262a2310131f1a0b1803222520040e,0x27140b04180e1628151b050000000901001c2a0f080607190c0a221a132911030d02122625211710242320,0x10d120e131b2110030f000000090711292326280a0222242a0015052504191a170b060c1c14160827181d,0xb041b0c10110f291c0000000002280e011d05121318080a03152a26271624141a070d17191e0922250623,0xc09150623270a0f000000240516001e1c072802120425290e260b1f19181d11082a010313101b0d141a17,0x2002a0a0d011200000003141004202725080b0e091e16181929171d1b0713240f0628110c1c261f1a1505,0x4201e03020f000000260019010c291d282a1627100d0a1c17051f210614181b120e25091508071a13110b,0x1b081905040000000b1f0c13021518260329120d1e2a1017220f07201109000e211a272814011c061d160a,0x1c180721000000081a14020e0603171f111013091b271904152005231e0129161d28000a0f0c2a0b12220d,0x30c1c0000001b2104110f18070e100917161e05291d0d1f0b19200a28221208061514011a132400232a02,0x161c0000001508171b250e022a291100100f0c1a190a03091d1312011f062007220d040521241e230b1418,0x220000000e09071a08181c172314262012240113112100151f0d060210050a1e1b1d0c250b2a1916040f03,0x1d160c191c1113231a0d0f27061500250a14121e0e050b0103181f2609022124041007201b081722,0x51e0104151928091012180d252407111c0327081d0f1b141a000a1721200c130b0e02162326221f06] (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem tri_67 : ∃ τ : Fin 67 → Equiv.Perm (Fin 67), TriRot (fun i j => i ≠ j ∧ i.val + 1 ≠ j.val ∧ j.val + 1 ≠ i.val) τ :=
  CycNineteen.pathRows 67 [0x121c2f21353b0f07201f404102061722140915050d2838331903260c233237100411243d303418271d363c2e2b2c0a29160b2a3f1e0813422d3a3e251b391a0e310000,0xc2535110e1f1537060a21283026394003190b203f123b2909233408161b2d3c0d0732332f2e13223d1e05410f243e1d2a3a2738422b2c041c1817311a141036000000,0x270937323007401e33292e112a1b41350f0008170c230a26222b3b1004423c14241f2819060e050b2c251a133e2d3a39153812181c3d1634313f0d1d2f202100000036,0x8393e30104020062e09133101332827123d1d2a3c2b211707341b2441220a050e3842361115253f3b2c0b371c0c181e3a16352f0023260d191a2d140f1f0000003229,0x150f183723322f272c161e101c381d3c3e06281b0a0e2e3a2d1f311a242a40411902170d3b35392900301312333d3f073642013414212011080c252b09000000260b22,0xa19123c3236301035001b1f283d3f09070d0f1a0e381d2d1416413a2c15260c312902032e201e372a2211393b1301342127334208254017243e2b0b000000231c182f,0x333f101441251708242f28271b16321d0c2c380209200d420b26402e2b0f130e341839122a3d3600011f151a213730191c0a230329112d3e22043c000000313b1e3a35,0x2e2817340f4229332d1c1f1e0d1037153c0116221b0a3a042c30180b1a00412f0c3f122b0902263e4014381d203903252435362331190e05271100000032132a3d213b,0x131a163d00370623220c360b322e202111251f4024032f053f0f351e2804103e3c17311c1b3a4114182d340126122b151d2c192a38022933390000003b0e0a4230270d,0x301421020526113500323420252d1b293d2822191c0c0f4037273f17121d182c1a3b2f3a162b240e0342010b230d36383e071f13103c04150000001e2e330639412a31,0x20260d1f1c133332300825213a0e3c2b41021e3429003f1d362237071b120538063e161527400131350310230c192f3b0f1a283d2a1718000000042d11422e242c3914,0x383a290621242f3222101d192002081e233f1436263c391a2d0f2c132e423b4031330e1c16151228413e050d09353d2b04341f25030000001737272a0701181b3011,0x193c051b2b34362414171c3d1d251e301f332c35130601210e08100f03112a18373a041a293831413e200a2f023f400028263b1207000000162d3922322309152e4227,0x21101b25340209391e1a262a1242233f3514183e3b3a28011c1d3c1119052b03200429303713173238073d0a2433410f2f062d2700000016401500362c311f0b08222e,0x112142733282c3d253c08343f2b21112407371e184215410a063a19170b2f39161a3031003202202913261c403b04103836090000002a1f351b050c232e2d221d3e03,0x51d2400400a1b1f1523013a3b390436373421034222192e081c2f0d3d181407382a2d0b171a112b1e3f0226352031090c33000000132728122c293e2530410632163c,0x1b2c263914122b0c2a331a1507030b053f2e3221190d171c00250a0130313d062f361e093c29343a16082d1f22421d200200000013412838180e2435403b373e270423,0x41b1f22282c4234011402160e073a0f192a2e311730083e39402d050c29351536233b2420262f130a1d413d03381a2b0000001c33272500063c32090d180b1e373f21,0x141e192e09163e1c03310e2b042a293b23383c0d2718240b01350c212f33071d2c051a37340806303f3a28220002390000003d0a41360f1b252615201f401732102d42,0x3f2f303b3a0b2a0a2702094020320531281e342d3e211a1141002b39330722371f16102903013c2523062c3536080000001b0e0d191d2e263d0f420424151838171c0c,0x1d0d0c04011722210212161a090b3618290f060a373b30082820252b1f1c1e3d3334263c3510272c112e03382d00000042393e2440313a2f00411b193f2a0e07230532,0x10363d0c1e043f0e3e07110627312d0d174140392b0200191b2f322a2938011a352e0f3b28222034260a2421000000050823373a2c09031c1f0b13331825421d123c30,0x3a310e18022d23052f2b3e24130f2c04343f2a1c33141f0027194241083c0d091006071b3236033b2e282500000038213d371a01220b0a1d201e4030352939110c2612,0x3101254119111d221b05140329133e372a1a3b0c0036351f302433420f2d380a12153a103f070e280623000000323d02042e2c1e261c39090d2721403c0b202b2f0834,0x1f112a1d0b0d00293720073c221e08382636273a3d101332351b122f0e16152b3e2c4134313b4239020000003f0633042d050a252e3023030c241a28210140140f091c,0x90b1c0f1d1b383f123b30230021243a202d04251408033d1e3916343502331705370c060111283c0000003e292b070e40322e2c27264236152f100d1341220a1f312a,0x3b3307120c012803403d0d1c2b0a421e2d3c292416350230050e0b3215343f133a25362e0f003e00000008311023372c2014381d21391f2a11224126172f2709180604,0x370c31030730191610181d053323152c0d0a122b2024140f3b0417003e13392701320e22212d0000003d293a1f2a08110b41423c09403f0226341e2e36382f28352506,0x18082d331a2713302304353f063a10242c0c201122324231343c191407030928263d1521050000003740000d2f0b25013b0f2b29172a381e3e2e1f39120236160e0a41,0x2f210a262a06391808240c3b160400200e273a3d011b220931101f4011282e35152d0532000000380f3e3f3c0b03420d23191441022936372b251217332c343007131a,0x2b2e42172c2910043c213f0d4014123d1618000105252322060c150a2d393626281b110000000b08332a350f093e24314103201a2f3a343230072737021c38133b190e,0x242a36353c001415092e2d12032718011d0e0d331a3e41072f132325343a11311b1c0000002808160c02422b2c0a26220640173b0b04320f3f10303819372905213d39,0x31823242641271117062b3e1a2c3d0b01080e09280f2a25380d02311440003f3b0000001033302e123239040a1c2936071e13151b221935423734162d1d0c3c052f3a,0x263a29070a1c25090c280319103c142a1b0b3e32151d18360f0524232e1a31110000000239411f1e0e35060813173b2d27002f3034422b3d3740330116120d2c04383f,0x3e350b28183108201a340f0c1115061440052610324112373d421e381c27020000000d132b2c2e1f0904363b0e1d3c24173f162d0301073929303a2f0a1900252a1b33,0x25042b200814010b3f0e0a13381d2f42301f3d07412a09182e331c1b1e360000002740282c123a3515370c193c11021a322100390634053117163b0f10033e0d2d2926,0xb07041a3110023e2b1b17001e112a193821350e1d013d0d0c4136300500000013283f421439332d2f34092937180f062c1f084032163b3c031c2e123a0a2627221520,0x230202a3b2e162c1f1e1533233e1a12001039370b17323404111d2200000042033c2b272d091401212f0f401805281b0a0c29063a3f350e383631133d0d081c194107,0x3903332c1b0f372a31363a2f34191f132e3b1012211e05063c1508000000040030423e14233f220a070d320e011a200b091d40171838112d413d161c2924020c2b3528,0x17161d2f39382d2b051322322c4019411a20241806340b14153e0000001f032125123c3508313d23040e30092a361c3a2e0d020c3f0f00071e29010a37113b3342101b,0x160506092f2b0d020e353b0a240801171504420f3a114013330000000014211f3f392e1d222523033c1c071b191e2a32183e0c0b3d2c121a103126413836303420372d,0x2224113827351c4241192c2d2f1203233a370715310b3e0200000009061017010a4014043d0d0f1830163b360526321f34251d081a201e3f2e330c3c0e211b00392b13,0x3d1338082e22261b421120090a181c28391d171f23040700000014163b3f342d02332c41193e0d150b0040323027053c35313a210c3724060e010f031e1a252f361210,0x60e093111193441040b322221302500181c1a3f0f05000000013d3b02203a401e0c3817420a102f36152303392e272837133c1b35243e12331d141f2608072d290d16,0x1c1f280a29240b01073700423917402e252f14080400000020380d363f3b121e1d0335163e053233130f2110340e1b18223d41093c0630270223112a31263a191a0c15,0xe223b361f3341140d3f0530171a273e1c391142000000032337003c0b1e1b020f1306382621401d323112253d34162f01281820041009290735193a0c2b2a0815240a,0xf2334011318030d28403c140b373b1622293600000033153e0a2012323d082a1c261b39412409071f100e111a21190c3f30312b0500022504063542271e2c3a381d17,0x2d32082b0d1d3538181533253d0c0a1f211100000013311b03363e3f37191a340710012a0e421604050927023a290b41261c22282412173b14202c2339003c0f061e40,0x2834150b212312171d25060e2e2413391000000011370c35161a041822412732090f1c080a033b3d2b380d2a07002c401b2d2605201f33013a420229143c193f3e361e,0x38153c1636031a26342d1229183b0f0c0000002c1019063f112e091d3a083e0b3d242723132a2b4017011e4241350d33392f25141f051c211b00200e042228370a0702,0x3c0a221004090740292a240f420d160000002341261a1c3817141337182c0e122e2f190c0b1f2d2127112b151e280035030830021d1b063a3b393605343e3d013f2025,0x2327010d2d1e0412193018170f02000000130c382c3d1b0a21092a0340371c2900081d2f1a063f36412414282e072226250e39113e1531203c050b3b421016353a1f2b,0x1a022c0517200a2e1101420714000000063a41234015163c2412032d362b190d390e08260c042a0925271f00321b21301e3b1c31373e3d102f38183f22130f290b281d,0xd372742250521311c0f042e0000000313152b3c0809200e123d391f010c301b41190b3f182338022d262a2c06221e17292407160a322f141a3b2811003a1d1033403e,0x323b1e0e422f3a0f0a2c23000000261b083e0129303f271a0217051539092825182b1340240c0406200b312d1d4134160d22213311073c2e2a1438101c3d121f000319,0x2c00131c200c181d0f3e000000410e2527032d26352939120d3101063c2f16192b0a0905070b1a4214213a3311102e231f020432301e2208282a3d34151b3f17403b24,0x343e001e163a2e2826000000081c092f2b42193b021f2920403f063d0d0a323627012a07041b0c05103c33241425170331150b22121a1d4123130e18302d3521110f2c,0x403d2e2d371a0e190000002c26282210091233061f3136163202213e42301d0f0b1e1800253c07240d291b0c042f1127142a3f35233b082b01030a1520171c41133405,0x2a291a23153f1e0000003d183c0531020b260a160307042410322e13380e061c084100250d30351722332f20420f0c3e19341b37282d2140361f1d2c01272b12141109,0x292b3219240e0000000d2f01410911070a351c0b3440252726183804313e0c081714220f0237122a42391d301b1f2d3f33200536152e10231321060003161e1a282c3d,0x112d021512000000361d19260c2f2b0a4240050438270e1013071a202a210b161435033e3a17290f311b370625011f1c30091e003928412c340d2232083f332e242318,0x720033a000000003841270805290c2d04221b3625161128421e0e1c09062c302a0b3401332f2119392b2e141240230a101724263b1837130f323f021d3515310d1a1f,0x36060f0000001f251327413931000d0e052402282a331e0c1d2c112920353b044230372d15190a261c172234383a102e3c2b0307012f1a182112231b0b093240161408,0x35170000000805133d1029042d1f071c022b03271239262f250b220e1d0d203a1100230a3818370c243b161e313c06421a013219363315302c282a214134141b092e0f,0x1e0000000315312d0b422a021f012e263b1b1300391c342318212c3510170f20320925113627190d3a12040708300e370529063e160a14221d2b2f1a280c243d3c3338,0x638390c3621030b351522301a2f1625131e3c103b1f3a07330a01292e2d1d3d2c120f00110805203f2731092a0e180d042b141b1932021c243e282326341737,0x3913222a321a1626311b3e3f38063617091d072f371e3a3b300221231f33290d0a1840142c10340c1c2728041208003c152e2d3501240519033d2b0f1120250e0b] (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem tri_91 : ∃ τ : Fin 91 → Equiv.Perm (Fin 91), TriRot (fun i j => i ≠ j ∧ i.val + 1 ≠ j.val ∧ j.val + 1 ≠ i.val) τ :=
  CycNineteen.pathRows 91 [0x4b550f2118254c2f26021a1f2c3d112e20422719590b4e3c480d49521b28295a1c54402a08042d5315070e3714324d363a03474a5157103835120c0a4f563f3443222b3913231650333e1e3b1731064645054430245809411d0000,0xe401d2e3c0f3310134f541b1e0523252a1f434b1714393e300a424a500b5847194c511a343b1149484e2c202622153d24094431060427354157362d3208565216375a3a4d0c1829030d122f46593855071c21453f28532b000000,0x3c174c2d1e52042e50200c38263b40240e4e3a5a393e0954283f4f4721234d3146250a1d2f1822071f10440d49151657563d0f552c33111330062b424800592a0b434112354b1c4534191b582708293714364a05531a3200000051,0x71c520e384e321d1944473e1f131006422b5605095135390b001e1b413a15142f0d571611432c1749450f0a37231a01482e224d2d085920404c3353253154184a3d3c345550580c2a46364f5a3f28242127304b3b260000001229,0x3756485049230a011a4a2c205a3a083e3b45551c323d47290957330b342f2b581e51411124461427020c10423c4f39260e4407154b221b2e313628301712135921063f53181d4c38434d164e520f2a2d4000190d1f000000542535,0x490d0025121042553d4e20112e0b541518411b2a1f1d29160f5213272f303917561e2c341c233b59362b193a3f57260e21220140033708333e2d1448351a534a024b4c3132383c584f450a44282446505a430c5100000047074d09,0x1b2b422f44091c0218245a4647291653543f1740484c3d3657591501520e37033233270841503c1e0d11385530343b105131560a144e004f200b0f042c2d43453a58254d1a22121f3e35284a132a1d49232e39000000194b21260c,0x292035244b571948430552263e103f03440b152d30012c1b251d092b533b514917134a1c42143d55542e000e4c36214f38463a4e22591a4712341816274d50560f1e583c0d37322345390c4011042f1f2a4100000002285a330a31,0x143312392b18573c0b3e101943285938020a3b44503a001c2346111e202141260e062d0c3229521a4b4a033f154e5a3142342a221f552e562c0140135349482f54040f453d471b354d1730164f5105275800000037244c250d1d36,0x411d5612163b3f470e1b3a24131c4548281a0c581930310536072710383553204f213c4c020d370b4a39523306431711265a5103573e492514592c232f32012b222d4b502a34541e183d1f4d2e154e0f0000004055004246442904,0x557082c3b140c1a4859292845394652530f36214d00201d4a240413192e22122a432332313e3a4b56582b351c3d4e50073f170d3c1844064f0325470e374251554c401e113002162d33261b345a1500000049012710542f38411f,0x2835511c3a012d0e0f14054458412f395a061e3b00594c57263c1b532b372423502046024055381929471f434a04271d4b5612081648030d1025300722173e1536134f11544e2a2e313432092c18000000335249214d3f421a3d45,0x523c494a3e301e41352c363a094655441f26510e05230f284556532a4f254e2b221a015912324c1d3b3d400719382e34040203175a431816424b2711140621334d3f2f581c0a57471b2939242d0000005448371000083113501520,0xa013b472928402b4b083e25511f191b4e1318331e151d5053362a0337483f4d305a4f2d454c1c2c38004a311a585654064910423a340521435246442e0f3d2212200b242609551757143c040000002327350216325907392f1141,0x3263c4441344f2d04195508291643274d381c5901351048544c1f4e494542252128185613370a503f241d17090c0b33365805023e1a121115143251461b202e4b312300402c3b0639072200000047531e523a2f3d2b2a574a5a30,0x3f2a023b1c241f3512364d0304092b2f063153374b4e0532292e0734452714004847174a382c4f5a515613011e333e3a2515234641190c4357543d1b2126390a2d11224c0840503c59160000001d4452490b181a20420d30285558,0x232d3a594e12201e17322e40331a3c294f3b3e392f58565a3421372557520d1c1f0c3643031b47350b48084b411342141916063d0a3854460e2c49090018150226454a51042a271d0100000044280722053f504d2b55304c315324,0x48222d5225412a2021491e133a044a503d3e285603055138464e1c2600095a551407354243060b0a2f44391a54595345580c3f471d323b1b333c2e15182c4b2957024d080f270d300000001923011f17162b400e314f373624344c,0x4e0f2c0d48191b4f5a4534054b08533f4620595141072d041c15254306383140350e16493e390200370b3d1e2a0a3c4c03274a50444232182f26292e541f300c474d0933233a2b0000005552241a36283b57582214561d01171021,0x553b055424203a4433180017531b26282147570c1a02325937482c5843340f152b2f04225608503e274b114a0b5a4c511e0146452a413c072531420609102e3d381d290d0a350000004f2d30364903193f4e1f390e401c4d235216,0x4229030c590d093e25470f4a5232043d2c1831171c37272a1a5328383950050e2d1f4e334d164346074f3f58574c44120b302410564b481d19492354404102082f1b013600000000063a2b3c21111e5155225a352620343b0a452e,0x254d195a302639384f4303310b51210234544e082a55172f441e0f3d284233181237050757130920353e0a1d3a3f0e53104749112b56580006244a50230452364c46591a0000003b411f1c292245011b0c0d2e48404b273c2d2c32,0x223a313d54030b30573f2f1d32013b4539442b3e2449464b1b550e1c510825345a2d20214a022e41055342284e3c3627095940190d471e122a18485852330c50064f040000003500380a29114d07232613560f1f4c4310372c1a14,0x504a0c32423523042210094b49060f303734292640083f3d2d51583c242a073e01001954144e03122505415a53205743312b4d56551f0d451b1a1c4c0a393621152e00000044474f020b52382f13271d282c113a483b1e3359460e,0x115072a43454d3127223c0b3f110509103354303d5a1c2d47020a04464003571a3429392c2b1f2f2e42370c36283a004e13504453064f0e0f584b414c3e263259000000213b4951231e1d083848240d25125520524a161b351456,0x3534061b262d24292021321642120a053c434b1d15105a0256374e0c4403401e234828015957533b390e494117091c4d3d4531363f2f504a001f0d2c07132b14000000382758220b550f2a25514c2e333e464f5404300852113a47,0x4c1828114f0a08583e2a263b380c150e03513f12552240001f23314529544730065613480b271e4a4e1c4b14430f415a352d2034102b36320904443c3d59570000003a21011742460d2f4d07252e390253493324161d522c053750,0x31043934073c3859010a163d202b362d05584c5027062e3b332a2f492513454a55461e521544000c18263a080e303209021153374e29412c0d1747285621000000570322420b194d5423351f1d4b12400f5114435a48243f104f3e,0x5802451a012b0305154c07354a3e2d1124250852262149060a3829000b0d27534e0f2a23174b32514f5a123913412219303c552f18281f3d1e0c0e3350000000312c44203f10460442403b56483416572e4d43375436475914093a,0x2e1a3e4b004221363a1f38392d072a355208243f495428253c14225518462c5140173d0a4e56311609035a293b0611204a4d4c320f275734481b50120000000e0547100b4f2f23190426130d3044332b435901410c451553375802,0x4a314b491b36120816301c00372c18434555023d0e274d214f441428581a324225233e2b5205592901514c090d26062d5a205707470335150b0f3c0000002238343b110424410c2a2f50532e0a46544817133f1933393a40564e10,0x38281645232a14033c0e1533355a17584150050a22430d5302185537312b1a2e27524b294447361c572f042d120119484c3e1b3f593d2c09563b00000051240f42213425071139081d0c3a54404d4a300010260b1346064e32494f,0x26464d30355836344c3d1d3f314756181510161b0d2a1a37133a085a3c0f1e4b2e2c4345014140030e570b25112709023212040c480a421424000000292b174e2852072d38330555495354061c190039443b3e5922504f23512f4a,0x3309180150530f560d2858343c35030c2e1430272d3f3b46382b4831364e111f4b4d244f042607254213554044051059492f3229120b155a000000194354451d1751161b374c0e4a0052411e3a231c0647393d2c022a1a0a3e0857,0x533d2e0f1f4f584c3b334b0a30433241354d1d574a36550d0c010356053f382f243e314e2a00481144040212392b08471642544950132000000006461c402c17451451525a0e093707590b18101b3a1e3c1a272615292528342d19,0x21442b4e0829514340315706484a4f471959580710172f0f4d30264b2c1c492a363f002e46011d051a33273e04521b2534503c5332090000000d035639143711413a12540c1e2002160e5a28180b453b381f42130a35552d3d4c15,0x4003151d343f1042475a19183d2d27264c0914533b390a2c201b595030431311492e452f1a1e2b521235324408291f584d334e01370000003a38221c16484a0407540c3e462128560e02005531170f3c414f0557510d360b4b2a06,0x5407500015082c27385341370631281458460b164e474a0c12134548091f364c593510052d4d0d02112934195144301a2e1b1c1d0000002b04332f173a43493e0e0f0a323c5a522240563f2a3b4f3d21202303421857011e394b55,0xc1f370914174a18450022481b3844044353201e294d12333e0f57190e580a540d413424393d303c233a28363203021513512f0000004b4007355a082d11463150561c470b55064c213f1a1d59164942102a3b4f012c2b054e2e52,0x34374a5117022f233655124207033e4e00224d110f1318560d5a051f3b102a4331572e1b194f1a541d01591c584950413921000000534c3008472d3a45253c463516520c2b0444322915143d4b0a202c06400b1e383f33090e2448,0x462c471e061c221b3709182b24171d3412153200133b01453149161133362335073c3a575352415621192e2650542a4e08000000304c140f03511a593f44251f58382d0a2f3e404b0b480d023955435a4f4a4d04100e200c42053d,0x9160e4c0b51493b58262357341d3936300d4f1507190441224a520a1f021c2c453d473a2e5408242b061421031a3f170000001246312d5505271e37332f40253e533848100f5918201b4b424e5611325001355a4d4443000c133c,0x1e3211330231524b4906483018241f0b1d21032f3e424f3508395a4456192d4e002707500e1a235820171c4d2553340000002c3c090f013b36054555134c38415110573d224643262e54155904403f143a16280a0d470c121b4a37,0x1a212402392f0d1542130a072819125733401f222e115017512746364e014a440f45544b00380c0e470843525a1e000000324f16042334582d411d3d370b554d251c35294826103a1409064c05533b3e301b563f59313c49200318,0x84c3d170d5a48112e4b27550a0013463a3745314f53143f101a56290f41120618043247162f2a421b5225490c000000283b590b0554433e1c0739244d3c1923031f360902014a40581d21351533510e572022441e38503426304e,0x13110d05403e282a23413f040852145651275a3231502509351c3d15480a164f33490c30074a060f003b1b45000000223c2418201e364d030146172f2b4e4c4b2955434239023a104458591a53370e54121938471d210b26571f34,0x2b512714474311175625283c165407420b0235553f4f211a4c103e055933041d1522490318404548264d06000000524612363038012a3937584a3a3b0f5a0a440d0c32193408001c1f2050411b1e2c133d0e2431094e232953574b,0x174f143858064e452b424a52562a3410132c4149512d240b041921082359483f051c5a00260a4d093c0d0000001f3555471d1654282037443b290131121527401125330e50431a392232464b0702184c031e1b0c573e3d3a360f53,0x1d2754433f21445a093849324c361e1a0d19504d3c40022b16170c14351252331b11061858592539240000002837010a4f4a2623342c3e414e48570b510e2a2d3b05474b5356290f1c130403003a5520154510462e3d1f08224207,0x1c410a200f5056162c1e4514012e37130857100b3303114a184b394c150c432d260952353d2454230000001f074647055525423a1b4d0e51383f4e3e59341a5a4028532a584f48213c060249192f041236442b002917221d3b270d,0x3e49551f0a390740410f3b1c1a4558080903012b53562252213d4b0e425a2f0c3f190d1205154a0000004f1118473829590b48132e1730264c282a023c27342c23501b574e004d442425514320063510371d36143a164654041e2d,0xf052a3528072700241c0e45553f500a1a012e3614484b4d2c16384113562619533058444c10000000463b183d3a0d4a571e3e0443212931515a154f060c1f42080b49031d3c375217224e2d2b471b09112f590239234020255412,0x511e434845473119083c130f402f0c54325222103a2e4114582820464d0706050a440b091f0000001c1d264c160003242c4e4b5a3830562a024f53181a230d57275939493b4a043d5001423f55252b110e1529212d373e1712361b,0x47303f191d0b29492840062717250d1c2d3c461f04411b0350202e540a264c0151122b0e000000570c373e2c48420f1843083b1a213931054a4d564e244b4f102a5a0255143207153a383353450952592f3d1358111e0044162322,0x3b193015134a59281e5856491d143340165a394e230d1f1107060b5712314f4644260f0000000147080a4d022925183f224b3d522f3c043a453e54345553054c24272e1c2c1b170e0c0338512a41501a4842002d4332211009202b,0x440c46280e4b17511b482a212253092b0f121a2c57203310113b3a4d5455565029180000003105140a4c2d24230d491e001f5259584f261c1316433f4e0207270141304a0339454232044047353e083d1d3406153c255a2e0b192f,0x2f4833034a4c2b3a3101460d1455471f072e44290b2458205904003b1e1d094528000000101126402c225157270805351c1819064d52210a3c42165a1b5041544e170e0f12533f1a3d43253649322d34023e4b2a301513564f0c23,0xd5053271a3d004e1f044251592101493f2d190f1b2b340a5a263b232229285200000015482518065540331324162056414c0e2a3602451e2e090b14054f2f580c32371d4a543e073530471c1203104b4d315711083c2c43464417,0x1625443c051b5a3355350b091c4957213e240f42022936473f431d324c514b00000053402312462d06270d0320144a130a37381f311e22190c0e41100452003018012c07592e1154154e582b08264f56345045281a2f4d3d48172a,0x4e04185111261c391d372d2a0d25201b07420136382b271e54122f174b000000403f415a28163050021a221f31290c2353453e080e460b52440921192e10434f3315054c1303590a244957145832475655483d2c344a064d350f,0x1147014d37404509300744360c02353a2b232f1a541b48310e08190d4b00000057052206254951151e1246324f2a1d042700391c33160b280a4e3e52204229551f4a503f2d030f242c214c13581059412638531734142e185a5643,0x322f265333371a50103a145a2142493b48560d4c1d0e5424152c1822000000070355120b2809132e413605040a40581f1739000f350c4e02590851254738234f1e2a4643573f4b1b304a2720061c31012d11163444524519292b4d,0x572e1e102a4437070616010c2b343a3c590e2d41180f191332035400000020274a14090d213004285a1f24054055230b461a154c421b172f3902082938584d00520a1d3b473153333649482c2650561c3525514e12224b4f454311,0x20531336221d350b005724590e373123011b2502341a2a125233000000151738424a141f2b580f4d3a21563b465043070c2c1e05111055393d454f270847160348264e44512d300a4b28095a323c190429542f4c492e180d41061c,0x2a2417262c1f3e0c294d4302195048325700214a2b254258010000002e2d5539373133104b514e04531a451b355613490d1c140923125a521d2f340e033a110b443c3d4628061e053b084f15165430361807200f47270a224c5938,0x27064f040c163b1405174e4c11580e312928135408571e3a0000000247320b37202a1c190d45443f525923480f513d211b43342b39500a1a4b10354a15072d242c2f1f3033121d2546552e265600534d015a3c093649383e182203,0x3938340619460e0d3f2b351e57232e590a4c0018110c15000000443a264d1d4847502113092d101b3e2801514b173352450f024f0b0753082932241a3b551216144e3156303d5a2025372c053c2722031c042a3658542f4a1f4049,0x1013400b2759021f32460d4754335a16314f0e3a212800000029502c0117001b41031120062a58260f3c57155518243014040c3b4a1d3d534d1e38454b0a08072e49562b0551343e3f3637234c22252f392d4e521c09123519481a,0x1952384610223d4d4e112b2a001e0b33251c3c041600000040341a17550650215801485a3a033937130954231b12073b3f051d144c2d2f59322e0a36410d1835203e271549422c5326310e0c571f4b4f2402474a560f2951302808,0x180b104132151d2c59032d2e0f26065a471633250000001f2a3530210204542808243b14220e564f4d500953342f4839203a431e5240380c1a1c37574a05583c3f2955234b0d0127512b193e3d3642004e4c17121b11493113070a,0x56004e37531a3c32542f082c250a520f221d0600000057515512172e2a183024340250583b483f31042d07102b214b4015265a1b1c4916361f4359050d3d143913093e01441933284a4223271e204d384c0341294f0c35113a0e0b,0x20e0922112e41241c121b5436303d01402f0000004a084f3a3e061d161e590b43104c0f335a550d2d2c182a56073732053858211745524b2b0a4d35261904203c004214252951491a2734390c5713311f5315234e0344503f3b28,0x2d1223130304180f4d0c302915271b1955000000352c38013b2f4c1a104a4408023659510a2e57452814213c333e5416501711004f3f1d4e3440262b0b220e0537390d0620072441565a313a433d0925524b1c53461f582a1e3242,0x36231b313d1e1526341a1f4302224255000000132504161900052b06114c35104d4b0e2c4f531718590f504738392f035254412d0c1c3a3c272a12015746443f0930144e4528210d3751200a3e29580708241d3b0b5a56322e3340,0xb3e25405248060a1d2d53100d0e240000003d45121e0726031f47393a1119042c1656175522152b344329502135143c0141095854441c4d4613000c5a2a4e3b3323055936204f2f284c18370230572e423231380f1b511a083f27,0x45421f2b2d4934060a54114d27590000003909232c160c1e2e22361204143e3d3c0b0855291d28444041170f001b51375310130e2401023f503a3b385857350d3048204f430525314e1c2f461a52212a331832560319260715475a,0x4308323a200c05124656332350000000113d40380a09260e494f0207274710163e2955311b3c2f36223f4e0b421c590f1d572524133b4a015315522a302851485a0d1e1f061a2d2c2b000317413534441937042e45181421583954,0x1f4b41555a382e372d1540560000004f233a52200c3253223d0b51331c005702040a263f30213e431425473431241e1b2f06084845352a424939580d44290913102b54280e593603191807504a3b1a05460f121d170111273c162c,0x4390b422f334313140d4c00000030121c172306580a5208195034180724215911531a1e471f291016202254051d003e3b0e2b4b02462857373d1b0301363a2632402a352e4838095a4156453f4a3c152c0c2d2725510f55493144,0x3d3f5a294d2c47572f390000004b41171436264306330b4927581020031b2e1a0c1d02253c1c211f30152a59453b462844480a35070d094c5537040042163201560824131952311153054a3454383e18223a0e2b23122d0f40511e,0x6542123360e014a07000000410f4e222f302a0338313c4039254d2d0d53183209591d3b0c42124c1955481610450444370a2e2c1a583f292656054911201e470024285a1b1f3d34274b08143343023a2b17461c350b5715523e13,0x240a363f4c274b250000000105401c2c04113714431203152f2d3516082034563d4f30530f3a5a2210231e46594a0c421a552157292e06541819021d313b3309490e13413e4d0b2b474417321f4e48581b280d3c2a073945003826,0x124529162e3a4600000002154448200d562a0a244c2659072b3223421a051f221d3b2528270c491343383c4f2c4d312f544035180014332d17111939364a4737040306101e1c4e010f573d0b09215a084b3034503e410e58551b3f,0x301b1a4f2105000000373d123944222a50350709562f1323240c3259145708293858154d1d0f203a46181600020e450d2d193625495147275a55114310033b280a34262e312b414e4c2c01480b42403f4a3c1e3e4b1c171f060433,0x3a362208310000002a23590e2f18005126292c4f523c304e05470d094044464113151b3e203f4b01033458274d0b253811352d333b5a1917281d100f0c4506123d07483756491f571e2e2421422b0a1604141a324a4c021c435039,0x2c432007000000210229312203573837364b4a3442183e2e1d113c242d391b0952324d3d1e170e4e582a0c2b47194f1c1f230d5115000f0444301340493f283a4612082641450a5a103b050150144c351a0625332f534816270b59,0x4d142f00000016464a3b211a104f51073804122e5a340618170e2d300c49010a0b2b033c5020243d4554154e524b40083e0d33431911131f3f534c2202350f1e394200270925263605474431372c41293258231b283a59482a1c1d,0x15100000004d133d11270453233c291d0c1e340d441f0e304e454a515a163a0f4c082f463f331b2a1749200601020a4b184f3739400507504700313228240b191c353b2c52362e48091a3e220312144359265455422d41382b2125,0x4f00000009323039030b25414620021e270c0428371c3a34064d43351d2c0e0d101b4426510742384c1636562211122333521a2e3d4a2b485450554b3e015a49531521401f242f3f082a4500292d174e31470a1819133b140f3c05,0xa0400503f442e392f3b152c4d1732383c205223554b31014f4a220c13164e4227540b19082a1e353d3e1028060f141f300e3a4049112b0726340903531d361a0229185643482d57124705374551214c2541331b241c0d46,0x1c3e461325220c34175812561a001e051135284b374c1409240f324f023654421f04491927213d1b53381d48552e40070b412015511016233f4d2a3031062b44452f3a57082d523c43330139264a0d292c03500a4e0e47183b] (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem tri_115 : ∃ τ : Fin 115 → Equiv.Perm (Fin 115), TriRot (fun i j => i ≠ j ∧ i.val + 1 ≠ j.val ∧ j.val + 1 ≠ i.val) τ :=
  CycNineteen.pathRows 115 [0x391032550a6a1f68487219535b441b4d1a17095859223d5627522e0e3c086e2b061502676f14292f36162d6c2c1d050d0b381c690c624065376b5a64183066712012605d333e3f462835234521110341046d57703b545161500f4f072a4b5c4e4c5e3463265f493a254a422413471e31430000,0x603431402b45365a700b1d4d1e3d5256381907415866540a21633a676851504a2533160c130e08235b5d04183e0f0655442f713009725e321510610d22276c2c1a262a374b5f1f53464e42492e284c6517626a6e6d35435714473c3f1c4f03646f203b48241b112d05395c29596b1269000000,0x53a13653d330c401b2158063e49263914464b042738642e1e6e2b3c4c4824682f2d343661535d4422574e09675f0800601d691f10280d5b6a0e704a6c315e2541545a32564572123b555c201a634315302c294d23196f183771074751174f6b522a3516590a1c3f660f626d110b4200000050,0x69455e4a134659120a015b4464433b41685f355a0e6e1a6a3e485c23344e31261e2c2758182e47601d400f16364b716c226f083a5d7061302052553c210d3f151f0042532b05331756664f376272510b67251c0c2a5754110932290628192d076d501b3d4d2f4c65634910386b390000001424,0x1e07273e1b440646112012174d45546d0e386a254f340d4c56090b304739661450556b3a67605a6426635e4e40365b23022a580f426829711670350c5351281a2f3c49596108103b0a6f2e1f524b4a721c432b57003d6e1d622d21656c333f190113692c18154131325c5d37240000005f4822,0x64520f4b12486801513234363f141c116a10221a674f492b2e17133b5d432029606338596d2c40373c5b090071313e501b53651856551d5a1e0362244e336e5e6c2a3d660d6f572535196b4a464226085c4c7041694723543928161561214d0c450b072f27303a020e1f5f580000002d720a44,0x6a552e28611470031c421a1343194d3b0a0c7251305946654a0150096e5a08494b245b355e62113c575f250d331b15362d261d7131402b1e2f1241271f584c45485d0f102a3f3a3e162368536d3804213437323d1829206b562269546f390e0066024f472c5c63644e0b600000006c17674452,0x626e1b6424022851491d38110e465f6b50481e556d43303c5d2f0540366521445c160f1f3d59142b2c6f6c32233a0b2633546a5270375312582e03042942314d4c720d4b691a2715680167573b4f0035415b09634a5e3e253f455a66194739206134560c0a222a1c2d4e000000107113186017,0x702014685b3c29224d3b24150c4b3666025706051204013410423148696037616c1d5f325935272c433d71534f1f6a52003921566d0e622f2a4e195e26630a1825656b5150721b416e175d1c13451e30586f0b110d490f3a5c2b3e464a1a47333f6703285a2e16386400000054232d40444c55,0x43673f446b4b30502c263256311f41183b2f1d2a254c044642346353211c5864370c662e0710193500036f226a55624a71691b5b154d3a405401245f5d162b36520d45330f3c142d395a6c51706e13116d4e6805490b5c0e27651e2812615e293d172302724f3806000000205748591a473e60,0x4d5919673110152c714c1b70025d08030c535e493b6c272572501c5c35695f551732123e066d66461f2d1d68573f0f6f643c1822203a36291a2b3023604a5616042e21244707634b3d51414f420028441365612f45144e5a4858386b4054521137431e33052639000000340e62012a6a0d5b6e,0x376b681a702245154e254d4c2403063e665e196433295a5d3c306d28711b6a62356e1c3b65482b322726520f1f51465c5f6113022a496f63005908501218382d4f04673f55013d57472f101e4b31175354400d36561607390e3414605b2e4a3a2c4121436c720000001d204409115823056942,0x53572f5f417123323f1b3d46581633063569593a562c6d482d3119221c405a20656a52141e3c032111004d725d494e2a4c043b1d474a1a43050a096b2517452467395c18280e29420736266e5b2e50106f4455545e63022b70276030086412383401154b680000006251660f6113371f6c4f3e,0xb254d1f525a54292a1511645e3248106c4a3f006b240661394b681a2f593e40674417094258415f1645633422194c1c7260514f2b4e2d6a1828573a1d383d505b2305030827125d330f2c3b0a49566d076636536e7165016921701b14042646626f55130000002002311e30472e5c353c3743,0x96033106a3e0b5c56380c185f3f232720401570454b521e080216341217516f49194e6b71036543472c316d4228552f4a1f4861113b4f5332585d251c67212e3c466e41441d061350375405002b01632a5a4c68302264693a35042436295b2659726c0000002d1a071b3d66140a625e394d57,0x4a316246375320394f132c3b156c58003d4b5c6361546e331b725b596671425a261467223628570c516a01063c5d2b0b1f25602f5f034952213e11324d43410a173464051e6804164c24084018693a2d2738122a6f556b656d1d351a025e560d4e23000000290747442e1c5030703f48094519,0x355055343b190e1a1e04152d3233441b48124f3d70215354646a2a27070d595e2e4a3c066c3a45366843131c294065412630474c5c4b5b0122606b206702005242581f253f515f14176938161d573109490b464e0a5662032b5d7237180c66246e0000006f6323286d4d5a052f612c083e3971,0xe51210d1c725b4e172941083620532f31307137001d6c3a2b2a2d541a264435191e031622434240605e32562e62580a4f0b6115483f55667046276f345c07395f3b5d286e14244902573d6950523c0f6547015a644d4b592c6d6b0933184504000000383e684a0513231f674c636a1b060c25,0x1c5851011003405d4565353a061724490d0763462d18621b5f0e1d3d4e3f483e02304a470f3300665c32411970051e155b4c5708380921644244340a2f1a0c2a2e43283c5a540b2269606a52236f4d2529716d27594f261f5355376c72674b0000006120562c143650165e3b396e686b2b0431,0x3f234c712c473202415437161f1c01285f185d394336383b494f6a205e532d51622f594b0072643e296c3a6f0d6d6b61192e352555214d170b300c65571b2708633d3c2a456068565b0915420e3310661e5207505c341a311d04445a464a0000000a48692b0f0540222426036758116e704e06,0x47334e6664503d355931366c105a1e6f2f261c3f092a000e3221453e0f22605d0a1b4b02300555120b3b37082011485728345e044961716b40072e1f2346296a271969435b0356725c3917380d5f6854424167523c6e4a634425583a240000000c2d2b5106164f181d2c704c6d655301621a4d,0x4f35221c1e4c1b36305e541245500c2d640941620f5f3452475d2519205b0a5c2a401d0138327200131f27076f56183d49633748212c65265706585931396104245a1a710b6e536a2e0e4e4b4a2f29703c053b6d55424d460803110200000028433f68666069106b6c3e672b44170d33233a51,0x121c44067230046f60396b5b3d1e3e212d052e4c6a19320b572952414b70235f4d021f2c465543620831646613226d6859360a2871383445485a3b4e0e3f4211401b63562661692f006e03545d37143c6c245c25531a015e2007100000000d67094f272b584a651d33350c512a183a470f5049,0x311b1a42271e120a3d583a410704661c446e0b4b215b56511364231d455d062d696d48703336543f6253380208302e2534192c014e4c204a144f68105a576360711f0c5c724d6c6f2f260939495e0e40465f436b473e3c0d0f3700000005283b656a2a3255503524521129000359672b152261,0x104a0d2569423b115f061c2e2c57305329280c2d48607020071a146d466f5e5634656a004c3d51506c4d6b3e396e131f32242b21086601625b550a122a0f545c224b715249433c64380359583127721d68045a230937454f4100000005440b615d151626673a2f35406333021e3f0e4e1b4736,0x2402431e49112e5e255a505963091f30333a4d545b10282d6b3b0a2f271235714a36643c20213f1b48676a0137072c3e6c325553265c692b46235f176f0e0b44036e4f391c044e084022050c72144b62060d34663d0f562a000000415d57314247526d0051455860704c3816652913151d6168,0x54460c2e630f4160230d21512b4e453704523143225808693d71674f062c6c12443e006a34276d5b1e280a655339144d661824074a5d482a0e05400255295a49362061725e4711101f4b6e0938643b422550163f2f134c00000059701d30011c35566b170b573c6f3a03152d685f335c263262,0x2f5c6130344d2606470e5e1d230f4c1465003b271628506b0a114a013e37053f5f39321852444f5d2a582457153d3c46483a226d1e364120080b7266622b25564913331f294e590c1938214354076f67532d2e1260040000004b0271316c51355b03635a0917695568402c7045426e106a0d64,0x412c4f020425690f6d593148420d0e33102b46524a3e096251443f611921036b30005e540a151a11146634294c184d012a5d2623075f1757383b3c53282d5c5b39704e1e3d494b1f5a67242f123235053a4506376c000000132e6863716f6065726e4708364356505855270b6a6422200c1640,0x380d525b1464245434466c396230490c4c562f4407374f666a351f03100f004233203b1255117163650853056b5c275915222a4d17043e72612128183a01135a472b6f2c6d4b6e5f5e06257029434e3d0e32312e00000067160223570b500a1a585d26192d363f0948605169403c1b4a416845,0x264c2b0f0d011c3c4605483d555811452c631b210c4d13595e126b290b1571162d4b563169472a3907095d176c0a5762505f68364319140034323f334241672854490e1a353823610320402553305c02704f370000002f3e4a6f066d656e642244516a2e5b084e27101824603b3a72525a6604,0x5f2e003301155c175a4b0e7219513d075d35446b4c70213e11406904234d0c0d1448137110024e223a62295b285363676a05541a3406245947572d1c0b6d3c6e5e68250a1d3961380f525512561660183b26000000582b2f2a644331504937661b083042416f03464a65454f360927323f2c6c,0x2b26056d551272480128091470236a5a6b0a2d343961163f18495e00600c3359436763686e640e452e52352410382a175c3d4f5d662f30155025221e0d40194b061d446f1b4c42044102474d2c36584a5f0000002951033b314e5b3c1a5646570f65376c620b53083e0771131c54693a271132,0x4912450858003825435b426a0d0a6147016f291732314c070e5772644a356567136c1a1e093705272b2f2e11481c0c0462140b4e6e513341532d0f06712a464f1d2c52603b1b02446d6b66241f0316500000005c5f395528684d3f5e633e593d3c705d3a34194b103056405423151836695a26,0x566a1e0c2a0916276c66180371116f682e5037204953052f5862085f3d280b1b5b54444c636e33613b103c39172631351407595a5125151f1c34432d653e0669306402482c674d240e12720f5c1a52000000384b134104405e2932014570550a2b4e3a4f1d46576d3f476b0d196000424a365d,0x46d1527600d2f4a62485d1b13015e0e19474e30722b2570355c384d5333140b5a6b213d455f5968203a3e522a320a4f1a0017423c1d16676e5b4c63610749402d410869510f2e50553b34446f120000000665562c183f666a391f585402367126090c1164316c0337100546291c43571e4b28,0x18562a1b2e5f39574a5214454f693f71532d1f265a421e4e3a61206a0d30624622030c491d1201190436604431344b0258596b5e5067111a0f6d4d3d3e1c3b703510434c6f5b655c63150a55050000002b27473c086c28484072410b21321609642c1329175d33662f38686e51370600540e07,0x34b3b1209496131650f665544681a023a4d6e141764722c634c47106c29402e115d3e0757386704530d452d5a084f1d054e3c35622a4a4651560616205970131c0b1e150c50540e604201180000005c3d6b393027286d34226a6f431f58193f23002f41377136695b5e321b482b5f2133520a,0x1937092344063f673951634e303a6859033c57663516220c5c656e381f461b1e043d11622b345e0b1517566a056b5a480a5b2d6f58502f07334b1a6d705d2a4c4d184754014f20322c1d600000005f12450071217210406c023e0f292e3b61081c554252131428490d69364341244a5364310e,0x5b431d5d0c413a6d3c1149316a2e42522b29584766673f71683618074f2416061209550a2f20301505013b336200231b13650f456c462a0d3d1714033969723e534e511c5964406061540000001e216f6b4b02040b44085f4d56256e104832341f385722632d194a5c1a4c2c370e70505e355a,0x225a4b371a52090512400607216e604a5e66262b540802433b183262641f0e4856534c03154f3c6b2d5067205971704e010a1e417211476d5f3510442c6823513e6a3a5b04310d65580000000c1d1c00551b69463338365d495c61143f134263302f0b4d45392e5724170f6c6f1934163d252a,0x3d6f6704167056215410331c033e314e7264126a38304445095e39113f02275b1f0a2b5c012d681a664b6d583265496e254d52434063372371141b0e0c005f2f3a50410b4f42515a0000006117550f0619601e485726472e350562085924344a2269460d156b2c5d3b136c361d533c1820074c,0x6d6954390821376461120732504871244b27254f1d6214131c38286c0323496657470e4568630f4d555a5b0b01726f3f6b201965600a51026709182c5c052d0d4e5e5317155626000000003c343d70466e35441a4c40424a3b1b361006525d2f3359581f226a433e045f3a0c2e31411e113016,0x146563173a59463015712f546928183f4f1e271d510d246d2937490b13365c01386f23414867560a33115760004d21320c08436a065e420468451f473d6c526426552d166b09000000505f624e05225d124a721c70316135663b40030f07100e025a1a44253e1b4c3934194b3c5b202e586e53,0x23f50631d3a17565e16133c5224340a6f1f30106c323e39431b7005146d25154229616519225c1c38415967545a694c20722700530b1860065f48353b4e47035745586423000000370c36072a5b111e2e312601622f7108554466404f3d096e0d1a046849285d126b6a4b4a0e4d0f51213346,0x8365d051531664b64570f226d56274f5c1613012f3d6a24713a413f2a4c1243551025261b17201d701c461a44026818296c5006006b096e651f1e3b726f3e4e6928594500000030344d4a0d4047613237396038520e3521075b5f53626311545e5867230c3c5a33492b040a42031914510b48,0x17473024111d492b37076d3e5d3b4b6a3f04553c1a356b1412273650020b5663452308293a575f016918610a51130e723d6434104c1c5c21594042545e1e4e004366680000002203061b0c6516536e2c62484a710f1f19206f6c6744602a38413246520933052515314f0d39705a284d5b2658,0x1a156e206665554c6f233938054a2c67463e21314d0017284404714516342603180853405f6a24075a372242582d4714540e5d0b3569124f6b19500164486d09025c0000005e1d681333114e3c100a6c5b493d1b1c6027721e570c2a2b2562513663063f435670291f613b593a0f320d52414b,0x6818691d0e4a4f0867142e0b495b0f16711a005034110c4d022d2c6e544b472a21273a191c40533d7204422656092024032936585a0513372862333e4844431b46000000702b606b015d124c661f555f320a3c102565526f156364456d6a4e39516141061e071759386c235c5e0d573b223f35,0x75b1c4319516a4d283c1f422e08226c525c38562a062f3d154a10553a2b02475e4e2957275a61186f1e50400e2c41126523333b391304113f0c534b4c370f630000005f0a6d211d05642d67016b460d445d1a174f206816601426724936691b00622471480959256e6658343e450b54357003,0x3c1772383f620534532d710c4c4055135b4e4a111f6d590d6e3d6f2c6a3e1e270960540b2a260757521b061d3035362e1002165f28440e56291c63611a2464000000220412235d43674658142b081545185e0003392125500141420f5c4d5a6c494866373a656b4b51684f4720690a192f3b70,0x6700243b1f6b6e5814223e3f72612b31493d17360541181c1d69605d1b44574f10280d212d072620501a5a435f06196a5648234b2759663945116c5c09530000004038290e0b014a12681e473a020c554c3c546f375263300462084e0a0371254d16655b702a645e0f2f13424635152c6d512e,0x2754253d052f01704b6c651e006032176915492902441c581a3f51370a63183b2b4f5a6d2e4606676123622c210c5330160f4a032d0d1f2466720b4c430000006b075e55402a6409261404134d1b4528390e5f3e3a6a486e4e2052423c5c411d38366f315747121908595b1122685d56507110,0x654e6d2d3c1f2b6e6327280e515f3a08676a6f5b4626114a6c250617493d3b33660442642c5069470a702f5c1457300f071e20162241584c44150d31000000054502003e5d1c371b211a39015e3f325a435548612e59241312540b0c09716b406853721819036252564b4d234f2a3860101d29,0x2d212619486f023e38503b1047222f701b230a422e092a57176d65135c1a4c046369625b050f31536a60305a6e613a341e5e3972242b522c1d2754000000115f441540125871285518071c59080c4914010325063f0d0e3d3251004d416b685d0b664b4e1620291f3c336456436745464f6c4a,0x663e4a114726420c445c4e6b1b130023563245090865336467155a4350612e1c41700b3f165b3431026d392b5e4f286953584c623024032d0d510000002c571e0f353b496a222a596c3c6f06710e050a604d1014205d1f5563461d1925404868185f176e290104721252543d214b07271a2f3a,0x1b3c025a4b6633105b56175f6b63403205016d193f0e51550053150d440336313b4c2f6e4924237146472c70645442222e061a1e654f1c16430000006a0412306f600a67141f4a52595e1d11574d0958206c452b2d723a2926082a483d4e275c3e0f282169351334180c0b68255061075d6241,0x343d045953244d0066705c614a624f42303f102c44505723160b0e1f2518434c03376517085249266d4e543c112b125d6e712e640f56601c000000484028223b1e3e136807215b0a6f580d366a206c19471d5e2d4b673251452f46276935295f0633016b025a311b0c2a4114151a5505630972,0x3e29116923575e2f02432b2a342d5d55701d40286f634718602e07154266092146252053516b5272544c161f19333538125c14316a274b0000001c0044641e260e5650064e596d6e0832306c65625a49100f034a053622410a610d6804011748675b4d241a375f133d3c1b452c0c4f3f71580b,0x1d045c582d283e140d4461231100120b18412c7155564b02051f5d1c32474d0e0f466d2f6b6635421772434c25165f0c4e210951456a0000003352306854536f013f0308653736191a0a5a48157034294a2e1b220650396024596c133820495b07316e673d27404f5e62692663572b642a101e,0x4514420b625453665519606f33156c5808033959014e2e105251356563115d07362a490e3f13703a250f1a285c43645e2b1b00681d000000094771290a6e1621726920265f0d670627044c6a61401f3e481217346b0538440c4f2c1c23221e302f24504632024d5a412d6d5b4b4a3137571856,0x14403544a40522d3b2f0424186d70290014691c2b1a195e4833534639056b60472126380d0917100c0b4c50276332583f3506110000000e0a7116071b556f61595b4b20425d15362572023a5122374f5613416467232e455a1e4d6a66436c3157285f620834682c2a12494e1f301d0f6e655c,0x2816074c210827413a49524a20386e4025592a0f620310423045265e0513702c5822245f17692e4e1a14110c4d3b601e046a29000000236c723112716b2f1f685506376167345c0d0b6532331950364835150a5b1b3c5d565143471d6409574b530e02396d5400634f01181c2b446f5a66462d,0x36064126541b44692b003c5d462a3948370e503224206f092268305a08494a19073b470d211d10334d51156b6d2752292328000000424e3103615e4f1e2559676e3a010f625771634356165c6c13641c0a185b02380c58531f4c054b35115f72553d2e0465606a2f4570121a2d6614340b172c,0x6e014862505d5f2407021e715a0543444a110f67142f42684e22041252191f6a290d2d2058703756345c0e10725b662b5e000000636d250c6036641530132e3165474d4f392617181d3e692c1c541a331b08355928060009382a0a2332513a0b6c4b452761535521163b03573d4c46496b6f3c,0x2c395a0371562d553e09466253272e15450b0d1e361c3a264d2437665b5c070554596f4a252912654e69335e5047514b000000706b200a611b080052163d145d194410011358494f04303f6d060f18311d3b2a0e3502723c6c171a675760216a486843342f4c6e1128642b22381f0c63325f23,0xd096057395e192a1f4d556e1a310a722149020b407120124f16246b334a2f376a451e113b610c510e151b626558010000005c3d5b2e704b5663446c5f501707186748473806523c1c2d146410295d3f03682c0f3653660523136d6f341d22273a4c3254464e2b00265a593569253e30042808,0x2e63580a2967034f3337161f6059565c1e1351683c390b50461d3d1461016d6c08620523281a2c41096b266e1b4e00000010642a1915454869543a57062236472b6f340e32535a400c3f5b7107173004386a52183e250d275f702d204c122f5e314d49354b003b0f11724a5d66552165241c02,0x6103282a4c164e13082c2d4940103c1f094f3e3b68484a04265b111e580e72343f4157250c1c0d246b29142f0b0000003831636c05711b69365e566a323a5d553d22355a1746190f205c371d6e664727502b3060125f594d5233156270061a183954640a2e512107236f025301006d674b4265,0x2a28476b18134a265d556f5a5429503d113653025c0f1d402c4d42351509381f610b6937432b6e035f0c68410000003c5162100a591b723e071a20600432243a23051757522f31394f5b0e3f2248674e16704b0863002106640d1c563b66582e6a144c015e49346c1e302519331265712d6d27,0x40051215363f1e1d094f64025942384c27587033370c3c4925282f0a30502c1a722e41085d3e1c54636e210000002d5a0e68046601570f5152184a19035e4d06292432621148006c23101f3d553b53070d34140b6a696043713a56224e1b35165f39206f311367444b5b17655c266b6d612a2b,0xc623813430e003f264e0a2c161a5b5d42682b6c4157351f3660291b116b6f08235e3d6904653b5967640000007024332f453150185239555c22496e664b0d270753544471253437511c3c5f305820610963283a4d32106a2d12011e035a726d4f21400b4a063e2a2e0214150f1d564c171905,0x4b086c0956290718195f45285c4f160d342e2472041e712a332c662b2652391d0b583160020c3d6f4c0000002d255d3b30127063235a2227133717146e201c41110e36352100384e651f531543061b692f466b51680a67423c4a5e503a3f4410543e620340645b4d1a055761326d0159550f6a,0x3b4d3507463713430f4170191c7147041f5d3606110140052a6f1b026b574b17203f285139183a29000000385b0d6710612c035569085014234c4e2f24566062121666216c0a0e5854441a680b6d4f345e72591531642d32336e2e2600423e5a632b223c5225453d5f1e1d6a535c300965270c,0x30682d314d391844362e1047291d574617341145646912012f4e4c065f2a3a25320f335d413f48000000190e386c5c08554f6254676e05221f662c70005b402b60596d65202807211b13630b043c6a6b0256230a1a035e583e52713b0d261c15500c517242613d143543161e5a27246f375309,0x3a385b4857635a28585323341241041d1622030d4e1b671a66474d32405e46366842186c3e2a0000005472350a20020e3b4311171330065c3c1e6e0510096a3f0b375500646b080762497021397144011f0c3369512d2c192924315f5627504f141c3d615d590f262b6d652f526f2545602e15,0x151d3c6a451a6561683529250a0e13575a31522e26022c6004236c0f2b1417303a18721b1f00000058394a0363106e16110d05196f48284749535140543b37226636276b3e55430b1e00500833592f384f5c2d5e716246641c094e3d5f6d077041063f2a20444267695d013234215b0c562412,0x1353405c220a503a2f3e622b3b47202a0642042365515f3731070d2e6f164f0239563528000000586e710b1e34591b11695a304a46180c54106c252117082612156b5b5e032905454b410f1a326138572c1927555d3f446d4360492d521c003c241d093601704868723d6a336414660e1f6763,0x6f0e64002005103b5c1e2a046e0b6d225402622f0646665f53084025721d52571b3a58000000185e59382b6916236c450d4a5a3c4b075d422e4915680f711a1761511427343335263263433167415b60113f194c0c24302d652c033e37287001566b1f12503d446a1c2139090a364755482913,0x581f175238344b0e1a472000682c355b2655483e714a29366f050331676e1c3a6d4900000054221341246512692a616b5a2b2f370a23190b04643d4502065153081e6c3b096316625f2e4d562d4466430f334007215c704c57301b3911720c591d42606a3c3f0132270d4625105d5e28141518,0x4c5e5341673b6f0418456a0f09391920362c5a081c72630634134e441e27322f0c0000000e6c2814123c173f5564225b35466e602547101d305d0556694d024a1b485f3857407029663149033d2d3e2b61233a1642150b5c21684b0d01656d1f0a2671072a332437596b2e625843521100541a,0x6364372b0b1721230c36562057186205436c326f4725686e614148724d04222800000034315d381e104f1f2a3b420d604b4415491a26593f4e1b5c39196658010a6d12134602035e3c2c3330693a062e3e3d1d6511085a14670e4c5b07000f5370712d4a5440094529272f6b5f6a352416551c,0x465d57725e4f086542174b0d350c6b361345051b316a072223673e2a282d41000000046f54166006190e553d3a2e1a202c375644686c5a384c4d2b093c0b181d4a621c02101e663415406d630f0169472430492903705f4e61112f0a585b1f212725333b5c6e50481432433f00712639126459,0x5e19650e685b431c406f02212a6b092e0b083d16101415290f205f4e180a0000001370335a713969010628312460072d1d660d1b12586c344f6e59424b1144356a384c5025173e0030055132034a62565d3a0c4526483722463f63491e2c04551a645c6d3b1f72236157473c2741362f4d2b67,0x441e3e4700431a3d0b61595804215a602465140a183c2b630c1009332e0000004e0e014d623b36493f2a12304b6611390f52256e0d6f6d354a484508381971205003564237134667706a5e292f2c021651070540326b4f26725f344c276823692d575b5d286c1f22153a0641171b641c315c1d,0x5d0f16184f2c5847720a5a653a0759346d37085c4b174115060d62490000001348014661031f2d30423f023b26693305686b0c1232356a5e63045b1b2b212f236457246c60521a314a2522501167272a141c6e28664e090b3640390e4d1e4c3e193c701d4410202e5345005f713d513829436f,0x4e0b594d066025493208014f0f6f283c5843204a130536417066440000003023406837271251021621356e04181738643a6d4b291b22005d313d6962070a03423b5f460d54656b4c2d6c52194839711f7209152650610c33111c535c2f452c2b0e471d146a245e1e34673f101a3e5a2a2e635b,0x516c6a5e30182a4224627201413c215f281c68223e330a673f0f00000031110970662e1a5323636e6455085d3d2f50376f16072d141202056d5c26345b450e544b4f04194d693248521e0b10604e6b030c59133944173b470d1565355a3a43364029254c0038712b460661274a2c1f1d491b20,0x212f2c32260b4c1e131f0d1a48365c09556d3353203b030f37000000626c673d16340672504b4a6a1b2b512561145670452d4e1c5243636f012923412e3c5b6b28083f460011300210472a603e1542175a6e241d65120a495d0c27690e38180571443164394d66041954223a3507404f685e5f,0xf1a6b490236627210333f52562617012224476e291523440000002170646838003c0a134a45250d3120034b663e1c6508511f3461325f192d6f2a2b271d093d5c0c0b073a30486d1116462e6335414c4014533b5b43692c1867280542376a501e1b54571255603971044e4d5d4f2f6c0e065e,0xa2d564f326135191d5d27374b7210256e513a121e072600000022160468644e3c1c60424041626c06133d1543672f2c09706657031a0b28240d6f5847235048144d3e4a050c4511492b710044465e523f01636a02332a0f34692036393165172e1f0853216d545c1b290e18553b4c5f306b38,0x6b272361512b601b031a40571d0637541c0d4c4e3d0b0000001e34360038106d151743632430047035460c64092959283e5645201f310713112c6a4d4f5f080f627165220219250548532f72410a2d39526918470e6f33124b5e3a5d67552e2a426c3c5814322616013f6e21504944683b4a66,0x2548183f0f0c112e2d6d514b4e6702501272654d6e0000000b326439175f01100e381b1d6a6f213b4405663a065e2963405549272c0046704168136956471537166107313c624c54364f190a5a232b59261f426c24453471033d332f20532a1e4a353e606b043043571c1a520d220958280814,0x50421f6c03320a5f524a6e270137253a2a2018150000001769061a473b720f22714d39053c1e090e4f6144634e6a340724336d671c2d54586443021d132e04572c21294066700c23140b1b6f35510d6800103f624811414b3d161255265953606b301945382b465b6536285a3156083e4c492f,0x234f103a5c072c0d16634405274d4a653e0f6700000045192400016f0c3b28726e2b71044b2f1f551c221851350e39136d474238575b430a6c2029464126300b2152062d36126a3d315962024c093f641a1758325a2a50682e6b54251b6940560849531503661e616014371d4e334870343c11,0x483b0e515968471f296e434026700b0f15710000006b5535033c0063310719581c06302a5b5c1617560a6927124a1d1a36016c144f102e440c136711336520463f2f234e4c18392809343a1b24046d4d571e2272412b3d5205386a21535d25625a322c3e664b6f425437506449080261452d0d,0x611463525386762043d575e6f5c69124e0000000a130f6c500c27266d2e63454c433f1023195b0232344f591c371f6670153a0d4453681b5a3c312249036558511a2c1d16203b473e21642b282a486e052f56240709141e6b0b5d336a0e542d294a3940714118173600550108524d4b427230,0x5c5f662117585171350c47632854291e000000030b49316f6d3e46081d4f690a1a5a224432256b0f0d420723025272564d3b0e392f33266819670455451f4a65374c11094824501c6a27182a146c59364b645d2c2b3a5770300113002d343d431040055e3f5b0641201553126e162e3c4e381b,0x29303a2c5a550d20053403350b1b150000006b13281f2d324c6c566937584e243164072b60681d2a403310712f41175147676f2e5e0f6e092565013f500c48196d11391422161e275d1857464f3e546a59420e4943665b3600233b4a4b5f02525c451c7004120a5306443c724d381a2608213d,0x422436146c0431072e6b222f085e0000006754576947434f20263c4c013a5b1827725c2d2900466d28123f214a1e407139033e2b0b4556065d02651a526a551c3833191153156f704d3d130e685a2a374e165044614b17106e66093430411b3260050d5f23481d3b2c58351f0c51490a25590f,0x6c2a3d223e4e3c52206026691700000051212807233a584754550f4a433204110171453970061b2e5e1d0d49681a104027093824161f4403353f465b084f2c0c34291836416a2f336b61562d025d120e31574d19146d050025502b5948626e4c3b1e5a301c67155f42530a6f0b724b665c1337,0x5a495f56283d0f536e24255c0000003839333435630a603014431e182d6761706b1f15481a5e6c082f022a4d07040003464b320e2901572e26503e5d587268100d421d6d273a4f713f452b41596a2c2036541109164a1362470651120c3c05376922441b4c1c524e211931555b40170b6f233b,0x332220604e2d7138272b4f00000003191d70430e0d2e480040460c51591e45412c352a245c04325a393058363f1525061c57440502166b4d556a6d7211523a3c1009266e316c181a534a615e5f680b1b69283e13015b4937421f3d64470f6f234b3b1456072108624c506317122f54290a5d34,0x1f400a3c426914372164000000550d6141396c38603f65164519545b09252b00591a6e5626010b5c3e441c4a0c24036d31175f332e1e2c0f121d2f5a05624b722a276a631810474d3a70485d6b4c3d3b2d535143341b292358490e041308200615073650355232306f711128025e4e2246574f,0x573249455d2e1d1650000000253446264d3b3c6d1b233903555402605142156e3e5c1966370b6a5271271e6141485e5f21115b59330c3f36172f071314120529091c722b30440f3a4e4c355a6465084b631a4f314001180a060022384310242c040d4a2d1f580e7047206f2a286c3d6253566b,0x2b39535f5c34630000006d2212675e57546448155a3721191c172d3845134b2426364647420a1f5d3e234f1d503b3a0649286b4d6031086f160e43514c62590514703d4a32446671112035090b652f330204584e076c0c5b3c6e522c0d300f2a2729251b1a61015541562e181e107240033f,0x550a012f651c220000004c3039252d35232a16182c454e381f144b700e3c29325d05680f0b086f342407001b1e1237215213530c4117273d3e26362e4a611d43566c154d635c093f0d5f31664719571a71676442105a06024f4850115e2b3358280459496e3b5154034644407262605b3a206d,0x5961341635270000003f00263c522a69604c1a5d19120e72017033242c411d656407094311312f2d23562055046f4a49573e024736541e4e4d0f66671514326d0c252b3a5c3d0a2e420d4b22452140510829625f5846535b105a481f680b3b440318381c4f5e3771176e30631b285006130539,0x2066065033000000311c05602d4c726e59255b403a6f1f114b035571292f0d3c3d614d304439584f452e705f2b0b3f53371a12263b1464182724212a015a69381363092319415e355708073e1b561d0c6a510f0046681e1554424a2c220a6749175c4e651062020e5d28524804321643363447,0x110c29360000003300675f43382f1d4b325a5624424069530d2b613a41623c0f28311452641b1509302505130301045418273d460e6508502c4a604959704f025d2d16346866555b72483b6b371c39710b2a6f35172e6a3f4c105751441f064520190a1a47235c584d223e5e264e6312071e21,0x16410b00000063090e1853502f6a141a3c06236952685e08625f214b48203f390d5b4055664a44383d193637494c2647670c7232640235102b424f0f466b1b6c5a0a5770243b1301224365175860073a4d3e4e33152c110428314561292d1d03052e125c301e275100252a7156341c5d591f54,0x5213000000205d454c3a080a1402072c405b660c57274d1d38393b4265003d694f5f6c5a72563e0503594b540f6809311750015c043467335e2a32286d60101f584a1b6a1a356251447106233f182e2664612f0d193015240b36552b6b46634725370e1e5311223c43482149162d29411c124e,0x320000002f35485957300b2961534e2b0f1b4265032d3b4b415643525a102a501d122c1c140d132837684045602116193c3f4d0954644c256269475163496b0e00012e0c064a581e246d44043634335b1511665d22273107170a5c4f55230802463a5e055f181a6e6726723e6c20393d386a1f,0x290723570b222a4a096c2b5143476b0e6150521b31280a120c2406344d0511105e35491e2518655c2e1a033d275d6e672c3739385f02414b262d150114680f62581f5a1c69643a455b200d63136636084f544c1617595330323e2f3c6f216000554e1d6d566a4248043f463b44194033,0x84e402a645b06033033373505510744011f53556127656b4f68226a1a0c6f575d15560a50480f215f14523c5409631c46133a2932494b001d0b3f10396670174a1b4336412045623e341e5c195e28586c67043b12382f26242e6e4c2b4d166d18591142470d5a0e2d31600223252c3d69] (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem tri_139 : ∃ τ : Fin 139 → Equiv.Perm (Fin 139), TriRot (fun i j => i ≠ j ∧ i.val + 1 ≠ j.val ∧ j.val + 1 ≠ i.val) τ :=
  CycNineteen.pathRows 139 [0x7c337e858044820263558451864d88498a450a610c430e79107b127d147f1653185b1a5d205f088341232462266528672a692c312e6b3019322d3417362b38153a293c133e662581057507210373461f48714a1d4c6f4e59506d520f541b564f584b5a475c575e601e3d06390435682f6a876c896e09700b720d7411763f783b7a371c4222644027770000,0x4048270388427c3e443a63362132612e802a5f261f225d1e1d1a5b161b1259081946570a17065582157e537a13765172116e4f6a0f664d620d5e4b5a0b564952094e0e048907853c653883348630812c41287f243f207d1c3d187b143b10790c398a7787374375053525737833747170316c6f682f646d602d5c6b582b544a50294c234767456984000000,0x80878227844565578653884f8a4b0a470c630e00107b127d147f168118551a5d1c5f226108854325266428672a692c6b2e33306d321b342f3619382d3a173c2b3e154068297905770723467548214a734c1f4e71505b526f5411561d58515a4d5c495e596062203f063b04376a316c896e09700b720d740f761378417a3d7c397e351e4424664200000083,0x29468a447e40013c653823346330822c612821245f201f1c5d181d145b081b48590c190657841780557c157853741370516c11684f640f604d5c0d584b540b50106b09078689673a85368832832e432a812641227f1e3f1a7d163d127b0e3b0a7945390077053727757a35767372336e716a31666f622f5e6d5a2d564c522b4e424a25496947000000873e,0xd620b60095e065c875a8258835681547f527d507b4e794c774a7548734671496f016d446b426940673e653c633a61385f365d345b325930572e552c532a51284f264d244b22071c021a0018431641143f123d103b0e390c370a358a338831862f892d842b85297e277c257a237821761f741d721b70196e176c156a136811660f6480450800000020471e,0x67866584638261805f7e5d7c5b7a597857765574537251704f6e4d6c4b6a49680866456402620060435e415c3f5a3d583b56395437523550334e314c2f4a2d482b462903270121071f3e1d3c1b3a193817361534133211300f2e0d2c0b2a09288926872485228320811e7f1c7d1a7b187916771475127310710e6f0c6d0a6b8a6988474000000025442342,0x2b6429622760255e235c215a1f581d561b5419521750154e134c114a0f480d460b030901894487428540833e813c7f3a7d387b36793477327530732e712c6f2a6d286b266924631e611c5f1a5d185b16591457125510530e510c4f0a4d8a4b884986470845820280007e437c417a3f783d763b7439723770356e336c316a2f682d66040000008467226520,0xb8409828980877e857c837a81787f767d747b727970776e756c736a71686f666d646b626960675e655c635a61585f565d545b525950574e554c534a51484f464d034b014904023e003c053a41383f363d343b323930372e352c332a31282f262d242b222920271e251c231a21181f161d141b121910170e150c130a118a0f880d86000000434447424540,0x312a2f282d262b2429220420251e231c211a1f181d161b1419121710150e130c110a0f8a0d880b862c8489828780857e837c817a7f787d767b7479727770756e736c71056f6869626760655e635c615a5f585d565b5459525750554e534c514a4f484d464b034901474445420240003e433c413a3f383d363b3439323730352e33000000276a066d666b64,0x6b45053d07670c3b0e65103912631437162118351a551c611e172013220f241f26286483067f047b3075324b344d364f38513a533c573e854081427d44790149038a460b2b1d4c114e0d502952895441564358005a025c1b5e2360256627624787696a2a6c2d6e2f703172777433765f78737a5d7c717e5b806f8259842e6d3f00000088682c8648194a15,0x49822d7e477a4a764572876e026a85660062835e435a815641527f4e3f4b7d893d057b6b3b40793c393877343730752c352873243320711c12186f1486106d0c4c8844848a8029740370276c656825646360235c615821085f0e1f505d061d465b011b42593e193a57361732552e152a53261322511e111a4f1654044d0748000000690f2f0d312b7c6778,0x53f07690e3d1067123b1465163918231a371c571e632019221524112621282a66850681047d3277344d364f38513a533c553e5940874283447f017b034b466d480d2d1f4a1b500f522b5409564358005a025c455e1d6025622768290849896b6c2c6e2f703172337479763578617a757c5f7e73805d8271845b86306f4100000047648a6a2e884c174e13,0x2f80497c4c7847748970456c876802648560005c835843548150414d7f093f057d6d3d427b3e3b3a79363932772e372a75263522731e141a711688126f0e4e8a01860a822d7e4672296e676a27666562255e635a2308611021525f061f485d031d445b401b3c593819345730172c552815245320131c511856044f074a0000004b846b11310f33697a2b76,0x76b103f1269143d1667183b1a251c391e592065221b2417261328232a2c68870683047f3479364f38513a533c553e57405b428944850181037d464d486f4a0f2f214c1d4e19542d560b58005a025c455e47601f622764296a2b084b096d6e2e703172337435767b78377a637c777e618075825f8473865d88327143000000490541660a6c308a50155211,0x4b7e4e7a49760972476e896a45668762025e855a00568352434f810b41057f6f3f447d403d3c7b383b347930392c772837247520161c73188a147110500a03880c842f806b7c2b70696c296867642760655c2508631223546106214a5f461f015d421d3e5b3a1b365932192e572a17265522151e531a580451074c0000004d8631826d133311352d784874,0x1241146b163f18691a3d1c271e3b205b2267241d261928152a252c2e6a8906850481367b38513a533c553e574059425d440901870383467f484f4a714c1131234e1f501b5217580d5a025c455e47604962216429662b6c2d084d0b6f7030723374357637787d7a397c657e798063827784618675885f8a3473000000004b0543076d680c6e320a5413562f,0x507c4b780b744970096c476889644560875c025885540051830d4305817141017f423f3e7d3a3d367b323b2e792a39267722181e751a0a167312520c468a0e8631826d7e2f7a6b6e2b6a69662962675e2708651425566306234c614821035f441f405d3c1d385b341b30592c192857241720551c5a0453074e0000004f8833844d806f153513374a762d72,0x166d18411a6b1c3f1e29203d225d2469261f281b2a172c272e306c0906870483387d3a533c553e574059425b445f010b0389468548814a514c734e1333255021521d541956155c455e476049624b6423662b682d6e2f084f0d7172327435763778397a7f7c3b7e67807b82658479866388778a610a3675020000004d0500076f14436a0e70340c58315a0f,0x4d7a0d764b720b6e496a09664762895e455a87560253850f000583734303814441407f3c3f387d343d307b2c3b2879241a20771c0c187514540e480a108833846f80317c4c782d6c6b682b6469602908671627586506254e634a2346610121425f3e1f3a5d361d325b2e1b2a59261922571e5c04550750000000518a35864f82527e71173715392f746d70,0x1a431c6d1e41202b223f245f266b28212a1d2c192e2930326e0b068904853a7f3c553e574059425b445d0161030d460948874a834c534e75501535275223541f561b58175a336049624b644d6625682d6a2f703108510f737434763778397a3b7c817e3d8069827d8467867b88658a790a630c3877450000004f050207711600186f6c1072360e5c115e47,0xf784d740d704b6c0b6849640960475c89584555871102058575004683014342813e413a7f363f327d2e3d2a7b261c22791e0e1a771656104a0c128a35867182337e4e7a31766d6a2d666b622b086918295a67062750654c2548630323446140213c5f381f345d301d2c5b281b2459205e04570752000000530a3788518454804f7c731939173b6f722f6e,0x1e6f2043222d24412661286d2a232c1f2e1b302b3234700d060904873c813e574059425b445d015f0363460f480b4a894c854e5550775217372954255621581d5a195c355e13644d664f68276a2f6c31723308531175763678397a3b7c3d7e83803f826b847f8669887d8a670a7b0c650e3a7947000000510545077318021a711c006e127438106049624b,0x4f760f724d6e0d6a4b660b62495e095a47578913450587770248850300448340433c813841347f303f2c7d281e247b20101c791858124c0e140a378873843580507c337871742f686d642d086b1a2b5c69062952674e274a654625016342233e613a21365f321f2e5d2a1d265b226004590754000000550c398a53865682517e117a751b3b193d31706f6c,0x2200242f264328632a6f2c252e21301d322d3436720f060b04893e834059425b445d015f0361466548114a0d4c094e87505752795419392b562758235a1f5c1b5e376015624b68516a296c316e3374350855137778387a3b7c3d7e3f80858241846d8681886b8a7f0a690c7d0e67103c7b4900000053054707751a451c731e0220717014763a12644d664f,0x11744f700f6c4d680d644b600b5c4959091547058979454a874602018542003e833a43368132412e7f2a20267d22121e7b1a5a144e10160c398a75863782527e357a737633726f662f086d1c2d5e6b062b546950294c6748270365442540633c2338613421305f2c1f285d2462045b0756000000570e3b0a558858845380137c5178771d3d1b3f716e316a,0x263128002a652c712e273023321f342f36387411060d04094085425b445d015f0361466348674a134c0f4e0b50895259547b561b3b2d58295a255c215e1d60396217644d664f6c2b6e3370357637085715797a3a7c3d7e3f804182878443866f88838a6d0a810c6b0e7f1069123e7d4b00000055054907771c471e752045227324027216783c1468516a53,0x5172116e4f6a0f664d620d5e4b5b0b174905097b474c8948450387440240853c003883344330812c22287f2414207d1c5c165012180e3b0a778839845480377c75783574737031086f1e2f606d062d566b522b4e694a294667012742653e253a63362332612e212a5f2664045d075800000059103d0c578a5a865582157e537a1376791f3f1d41336c7168,0x2a022c672e733029322534213631383a7613060f040b4287445d015f0361466348654a694c154e11500d5209545b567d581d3d2f5a2b5c275e23601f623b6419664f68516a537035723778390859177b7c3c7e3f804182438489860088718a850a6f0c830e6d1081126b14407f4d00000057054b07791e492077224724752645283374187a3e166c556e2d,0x1370516c11684f640f604d5d0d194b050b7d494e094a474689014542873e023a85360032832e242a812616227f1e5e1852141a103d0c798a3b865682397e777a37767572356e712031626f062f586d542d506b4c2b48690329446740273c653825346330232c612866045f075a0000005b123f0e590a5c8857841780557c157853747b21411f43736a3308,0x2e693075322b3427362338333a3c78150611040d4489015f0361466348654a674c6b4e175013520f540b565d587f5a1f3f315c2d5e2960256221643d661b68516a536c556e5774397a3b085b197d7e3e804182438400860988028a730a870c710e85106f1283146d1642814f00000059054d077b204b22792449267728472a352c45761a7c4018702f7237,0x536e136a516611624f5f0f1b4d050d7f4b500b4c4948090347448940453c873802348530262c832818248120601a54161c123f0e7b0a3d8858843b80797c397877743770756c33647106315a6f562f526d4e2d4a6b462b016942293e673a27366532252e632a680461075c0000005d1441105b0c5e8a59861982577e177a557615727d2343210035087322,0x3277342d362938253a353c3e7a170613040f01090361466348654a674c694e6d501952155411560d585f5a815c2141335e2f602b62276423663f681d6a536c556e57705972317c3d085d1b7f8040824384008602880b8a450a750c890e73108712711485166f184483510000005b054f077d224d247b264b28792a492c372e47306b781c7e421a7439763b,0x156c536813645161111d4f050f814d520d4e4b4a0b4649010942473e893a45368732282e852a1a268322621c56181e1441107d0c3f8a5a863d827b7e3b7a79763972776e37087306335c715831546f502f4c6d482d036b442b40693c293867342730652c6a0463075e0000005f1643125d0e600a5b881b845980197c5778177455707f2500230275243566,0x362f382b3a273c373e407c1906150411030b466348654a674c694e6b506f521b54175613580f5a615c835e2343356031622d6429662568416a1f6c556e577059725b7433763b085f1d8182428400860288458a0d0a470c770e09107512891473168718711a0185530000005d0551077f244f267d284d2a7b2c4b2e393049326d34797a1e80441c783d7e3f,0x556a15665363131f510511834f540f504d4c0d484b030b444940093c473889342a30872c1c288524641e581a201643127f0e410a5c883f847d803d7c7b783b74797039087726355e735a33567152314e6f4a2f466d012d426b3e2b3a69362932672e6c04650760000000611800145f10620c5d8a1d865b821b7e597a19765772176e812702254537687506,0x3a2d3c293e3940427e1b06170413460d48654a674c694e6b506d5271541d561958155a115c635e85602500376233642f662b68276a436c216e577059725b745d7635783d7a3f1f838444860288458a470a0f0c490e79100b12771409167518891a731c0387550000005f055307812651287f2a4f2c7d2e4d303b324b346f367b38317c2082011e80410861,0x17685565152153051385515611524f4e0f4a4d460d014b420b3e493a09362c32892e1e2a872666205a1c221800148110430c5e8a41867f823f7e7d7a3d767b723b087928396a755c355873543350714c31486f032f446d402d3c6b382b3469306e04670762000000631a02166112640e5f0a1f885d841d805b7c1b7859741970576c832945274777063760,0x3e2b403b4204801d06198515480f4a674c694e6b506d526f5473561f581b5a175c135e6560876227023964356631682d6a296c006e237059725b745d765f78377a3f7c418243860188458a470a490c110e4b107b120d1479160b18771a091c751e468957000000610555078328532a812c512e7f304f323d344d3671387d3a333c2f7e2284032008632144,0x5767172355051587535813545150114c4f480f034d440d404b3c0b382e340930202c892868225c1e241a02168312000e600a4388818441807f7c3f787d743d087b2a3b6c7906375a75563552734e334a714631016f422f3e6d3a2d366b327004690764000000651c451863146610610c218a5f861f825d7e1d7a5b761b72596e196a852b4729493962775e,0x423d4401821f041b80174a114c694e6b506d526f5471567558215a1d5c195e15606762896429453b663768336a2f6c2b6e027025725b745d765f78617a397c417e43840008658a470a490c4b0e13104d127d140f167b180d1a791c0b1e772048095900000063055707852a552c832e5330813251343f364f38733a7f3c353e31402d062486462223878803,0x192557051789555a15565352134e514a11464f010f424d3e0d3a30360b32222e092a6a245e20261c451885140210620c008a83864382817e417a7f763f087d2c3d6e7b063b64775837547550354c73483303714431406f3c2f386d3472046b0766000000671e471a65166812630e230a618821845f801f7c5d781d745b701b6c5969872d492b4b7960395c,0x1048421061d89194c134e6b506d526f5471567358775a235c1f5e1b601762696409662b473d68396a356c316e2d70457227745d765f78617a637c3b7e4380008602086725030c4b0e4d1015124f147f1611187d1a0f1c7b1e0d2079224a0b5b00000065055907872c572e85305532833453364138513a753c813e374033422f443f82268848248a460a49,0x59051909575c175855541550534c1348510311444f400f3c32380d3424300b2c6c266022281e471a87164512640e020a858800848380437c817841087f2e3f707d063d667b6239567752374e754a354673013342713e313a6f3674046d07680000006920491c67186a146510250c638a23866182217e5f7a1f765d721d6e5b6b1b27892f4b2d4d3b5e795a,0x8623061f041b4e15506d526f5471567358755a795c255e21601d6219646b660b682d493f6a3b6c376e33702f72477429765f78617a637c657e3d800082028845086927090a48104f12171451168118131a7f1c111e7d200f227b244c0d5d00000067055b07892e59308732573485365538433a533c773e834039423544310141034684288a4a260c4b0e4d,0x1b0b595e195a57561752554e154a534613015142113e343a0f3626320d2e6e2847242a20491c891809146610450c878a02868582007e837a4308813041727f063f687d643d6079543950774c3748750335447340333c713876046f076a0000006b224b1e691a6c166712270e650a258863842380617c21785f741f705d6d1d295b0562314d2f4f7b5c3b58,0x621041d5017526f5471567358755a775c7b5e276023621f641b666d680d6a2f4b416c3d6e39703572317449762b78617a637c657e67803f820284458a47086b290b0c4a0e4d1419165318831a151c811e13207f2211247d264e0f5f00000069055d0709305b32893459368738573a003c553e794085423b44370133034346488825862a0a4c28104f1251,0x5b601b5c595819545750174c5548150353441340363c113828340f30702a64262c224b1e091a49166812470e890a458887840280857c0008833243748106416a7f663f627d5e3b52794e394a774637017542353e733a780471076c0000006d244d206b1c6e1869142910670c278a65862582637e237a617621725f6f1f2b5d051d0d0b334f31513d5a7b56,0x41f52195471567358755a775c795e7d602962256421661d686f6a0f6c314d436e3f703b72377433764b782d7a637c657e6780698241844586470a49086d2b0d0e4c104f125118551a851c171e83201522812413267f285011610000006b055f070b325d3409365b38893a593c023e57407b4287443d013903354600484a8a270623882c0c4e2a1453161b,0x1d5e5b5a1b565952194e574a174655011542383e133a2a361132722c66282e244d200b1c4b186a144910090c478a89864582877e0208853400768306436c816841647f603f5c7b503b4c7948390377443740753c7a0473076e0000006f264f226d1e701a6b162b12690e290a678827846580257c637823746171212d5f051f0f5d620d355133537d583d54,0x541b567358755a775c795e7b607f622b64276623681f6a716c116e334f007041723d74397635784d7a2f7c657e678069826b8443864788490c4b086f2d0f104e1251145316551c871e19208522172483261528812a5213630000006d0561070d345f360b385d3a093c5b3e454059427d4489013f033b463748024a4c0a29062504218a2e0e502c181d1a57,0x5d5c1d585b541b50594c1948570317443a40153c2c381334742e682a30264f220d1e4d1a6c164b120b0e490a0988478489804508873602788506006e836a43668162415e7f5a3d4e7b4a3b4679013942773e7c04750770000000712851246f20721c6d182d146b102b0c698a29866782277e657a25766373232f610521115f641f600f375335553f567d52,0x58755a775c795e7b607d6281642d662968256a216c736e13703551027243743f763b78377a4f7c317e678069826b846d860088498a4b0e4d08712f1112501453165518571a1f201b22872419268528172a832c5415650000006f0563070f3661380d3a5f3c0b3e5d4047425b447f01090341463d48394a454c4e0c2b06270423561d0a3010522e1c591e89,0x1f5a5d561d525b4e1b4a594619013c42173e2e3a153676306a2c322851240f204f1c6e184d140d104b0c0b8a4986098247088938457a87060270856c006883644360815c41587d4c3d487b033b4479407e04770772000000732a53267122741e6f1a2f166d122d0e6b0a2b8869842980677c27786575253163052313616621625f5e11395537577f543f50,0x5c795e7b607d627f6483662f682b6a276c236e7570157237534574007641783d7a397c517e338069826b846d866f88028a4b0a4d104f087331131452165518571a591c211e5b2489261b28872a192c852e561767000000710565071138633a0f3c613e0d405f4249445d0181030b4643483f4a3b4c474e500e2d06290425581f5a770c321254302009221d,0x5f581f545d501d4c5b481b033e441940303c173878326c2e342a53261122511e701a4f160f124d0e0d0a4b880b844908093a477c89064572876e026a85660062835e435a81563f4a7d463d017b428004790774000000752c552873247620711c31186f142f106d0c2d8a6b862b82697e297a6777273365052515636823646160215c133b57395941527f4e,0x607d627f6481668568316a2d6c296e257077721774395547760278437a3f7c3b7e538035826b846d866f88718a450a4d0c4f125108753315165418571a591c5b1e23205d220b281d2a892c1b2e873058196900000073056707133a653c113e63400f4261444b015f0383460d48004a414c3d4e495052102f062b04275a215c795e7b0e34145632241f2609,0x21565f521f4e5d4a1d4640011b42323e193a7a346e30362c552813245320721c511811144f100f0c4d8a0d864b080b3c497e090647748970456c876802648560005c835843547f483f037d4482047b0776000000772e572a75267822731e331a711631126f0e2f0a6d882d846b802b7c6979293567052717656a25666362235e615a153d593b5b8150414c,0x6481668368876a336c2f6e2b702772797419763b574978457a007c417e3d80558237846d866f88718a730a470c4f0e5114530877351718561a591c5b1e5d2025225f240d26212c092e1d3089325a1b6b00000075056907153c673e13406542114463014d03614685480f4a024c434e3f504b52541231062d04295c235e7b607d627f1036165834280b2a1f,0x615421505f4c1f4842031d4434401b3c7c367032382e572a15265522741e531a13165112110e4f0a0f884d080d3e4b800b0649760972476e896a45668762025e855a0056835241467f0184047d07780000007930592c77287a247520351c731833147110310c6f8a2f866d822d7e6b7b2b3769052919676c276865642560635c2358173f5b3d5d434e814a,0x68856a896c356e31702d7229747b761b783d594b7a477c027e43803f82578439866f88718a730a750c490e5110531655087937191a581c5b1e5d205f22272461260f28232a0d301f3209345c1d6d00000077056b07173e694015426744130165034f466348874a114c454e005041524d54561433062f042b5e25607d627f648166831238185a362c212e0b,0x2352614e214a44461f0136421d3e7e3872343a30592c172857247620551c151853141310510c118a4f080f404d820d064b780b744970096c476889644560875c025885540050810386047f077a0000007b325b2e792a7c267722371e751a35167312330e710a31886f842f806d7d2d396b052b1b696e296a67662762655e255a635619415d3f5f834c4348,0x6c096e377033722f742b767d781d7a3f5b4d7c497e45800082418459863b88718a730a750c770e4b105312551857087b391b1c5a1e5d205f22612429266328112a252c0f2e23340b365e1f6f00000079056d0719406b4217446901150367465148654a894c134e4750025243544f565816350631042d6027627f6481668368856a87143a1a5c38300d3221,0x6350234c0148210338441f40803a74363c325b2e192a59267822571e171a55161512530e130a510811424f840f064d7a0d764b720b6e496a09664762895e455a87560252854e880481077c0000007d345d307b2c7e2879243920771c371875143510730c338a718631826f7f2f3b6d052d1d6b702b6c696829646760275c655825541b435f4161004a8346,0x703972357431762d787f7a1f7c415d4f7e4b804782028443865b883d8a730a750c770e79104d125514571a59087d3b1d1e5c205f22612463262b28652a132c272e113025320f386021710000007b056f071b426d4419016b0317466948534a674c094e155049524554005651585a18370633042f62296481668368856a876c896e0b163c1c5e3a3423360d,0x254e034a23463a012142433c76383e345d301b2c5b287a245920191c571817145510150c53081344518611064f7c0f784d740d704b6c0b6849640960475c895845548750024c83827e0000007f365f327d2e802a7b263b22791e391a77163712750e350a738833847181313d6f052f1f6d722d6e6b6a2b666962295e675a275665521d0061076385488a04,0x74377633782f7a817c217e435f51804d824984458600885d8a3f0a750c770e79107b124f145716591c5b087f3d1f205e226124632665282d2a672c152e29301332273411362523730000007d0571071d446f011b036d4619486b4a554c694e0b5017524b5447560258535a5c1a3906350431642b668368856a876c896e09700d723b183e1e603c380f3a62,0x464c25483c032344843e783a40365f321d2e5d2a7c265b221b1e591a19165712170e5508150153881306517e117a4f760f724d6e0d6a4b660b62495e095a47568952454e874a80000000813861347f30822c7d283d247b203b1c791839147710370c758a35867383333f710531216f742f706d6c2d686b642b60695c2958675427501f026300650a048507,0x78357a317c837e2340006153824f844b864788028a5f0a410c770e79107b127d14511659185b1e5d08813f2122602463266528672a2f2c692e17302b32153429361338273a110000007f8073071f0171031d466f481b4a6d4c574e6b500d5219544d564958455a555c5e1c3b06370433662d68856a876c896e09700b720f743d76391a0520623e3c642575,0x274a3e46250186407a3c423861341f305f2c7e285d241d205b1c1b185914191057081703558a15065380137c517811744f700f6c4d680d644b600b5c495809544750894c0c000000833a63368132842e7f2a3f267d223d1e7b1a3b167912390e770a37887500354173053323717631726f6e2f6a6d662d626b5e2b5a69562952484e210465026787078285,0x84038647675988558a510a4d0c490e651002127d147f168118831a571c5f1e6124630887002728662a692c6b2e6d3035326f341d3631381b3a2f3c193e2d4017426a2b7b0000002548774a234c754e215073525d54715613581f5a535c4f5e4b605b62642241063d04396c336e09700b720d740f761178157a437c3f7e3b80378289200126680729850579,0xa018042033e673a25366532842e632a23266122211e5f1a1f165d081d4a5b0e1b0659861982577e177a55761572536e136a516611624f5e0f5a4d560d5212040b078800000087388a348530002c832843248120411c7f183f147d103d0c7b093b0279053929777c377875743570736c3368716431606f5c2f584e542d50444c2b48274b6b496d8940693c,0x8849695b8a570a530c4f0e4b10671245147f168118831a851c591e6120632665628902292a682c6b2e6d306f32373471361f38333a1d3c313e1b402f4219446c2d7d000000874a794c254e7750235275545f567358155a215c555e51604d6a5d64662443063f043b6e35700b720d740f761178137a177c007e41803d82398409862b2203280801057b0727,0x82444640693c273867348630652c252863242320611c21185f081f4c5d101d065b881b845980197c577817745570156c536813645160115c4f580f5414040d078a00000009420a368732022e852a00268322431e811a41167f123f0e7d0b3d457b053b2b797e397a77763772756e356a73663362715e315a50562f52014e2d4a0c03294d6d4b6f6b3e893a,0x95d0a590c550e51104d12691447168118831a851c871e5b2063226528670803452b2c6a2e6d306f32713439367338213a353c1f3e33401d4231441b016e2f7f00000089057d4e27507952255477566158755a175c235e576053624f645f666826000641043d7037720d740f761178137a157c197e028043823f843b860b882d8a4b24462a6c6b07294c7b,0x48426b3e293a69368832672e272a65262522631e231a6108214e5f121f065d8a1d865b821b7e597a19765772176e556a15665362135e515a115616040f070a0000000b446d4089344530872c022885240020831c4318811441107f0d3f477d053d2d7b803b7c797839747770376c756835647360335c5258315403502f4c0e4684012b4f6f4d71093c0c38,0xc5b0e571053124f146b164918831a851c871e89205d226524672a69080b472d2e6c306f32713473363b38753a233c373e214035421f4433011d0370318100000009057f072b527b5427567958635a775c195e256059625564516661686a28020643043f7239740f761178137a157c177e1b804582008441863d880d8a2f0a4d6d5f26482c6e464e7d5029,0x6d402b3c6b388a346930292c672827246520251c63082350611421065f0a1f885d841d805b7c1b7859741970576c176855641560535c1358180411070c0000000d016f420b3e4732892e452a87260222851e001a83164312810f41497f053f2f7d823d7e7b7a3b767972396e776a37667562355e545a33564652314e104886034a442d51714f730e3a0936,0x105912551451166d184b1a851c871e892009225f246726692c6b080d492f306e327134733675383d3a773c253e394023423744210135031f467233830000000b0581072d507f5629587b5a655c795e1b6027625b6457665368636a6c2a4506000441743b761178137a157c177e19801d824784028643883f8a0f0a310c4f6f610e5d284a2e7048522b547d,0x2d3e6d3a0a366b322b2e692a29266722271e6508255263162306610c218a5f861f825d7e1d7a5b761b72596e196a57661762555e155a1a0413070e0000000f0371440d40103c0930472c892845248720021c851800148311434b810541317f843f807d7c3d787b743b70796c396877643760565c355848543350124a88464c016f422f537351750b384934,0x14571653186f1a4d1c871e892009220b24612669286b2e6d080f4b3132703473367538773a3f3c793e27403b42254439012303374621487435850000000d0583072f5281542d5a7d5c675e7b601d6229645d665968556a656c6e2c4706020443763d78137a157c177e19801b821f8449864588008a410a110c330e517163105f125b2a4c30724a567f582b,0x6f3c0c386d342d306b2c2b28692429206708275465182506630e230a618821845f801f7c5d781d745b701b6c596819645760175c1c04150710000000114673010f42123e0d3a492e092a47268922451e871a02168513004d83054333818641827f7e3f7a7d763d727b6e3b6a79663962585e375a4a563552144c8a484e0371442f4031557553774b360b32,0x18551a711c4f1e892009220b240d2663286b2a6d306f08114d333472367538773a793c413e7b4029423d4427013b0325463948234a7637870000000f058507315483562f58815e69607d621f642b665f685b6a576c676e702e4906450400783f7a157c177e19801b821d8421864b88478a020a430c130e35105373651261145d16592c4e32744c5a2d5c7f,0xe3a6f362f326d2e2d2a6b262b2269082956671a27066510250c638a23866182217e5f7a1f765d721d6e5b6a1b665962195e1e0417071200000013487503114414400f3c4d380b2c492809244720891c45188715024f85050035838843848180417c7f783f747d703d6c7b683b645a60395c4c583754164e0a4a504673013142713e33577755790d344b30,0x1c731e512009220b240d260f28652a6d2c6f327108134f35367438773a793c7b3e43407d422b443f0129033d4627483b4a254c7839890000001105870733568558315a835c2f627f6421662d68616a5d6c596e697072304b064704027a417c177e19801b821d841f8623884d8a490a450c000e151037125575671463165f185b1a572e5034764e5e81606b,0x713831346f302f2c6d282d246b082b58691c29066712270e650a258863842380617c21785f741f705d6c1d685b641b602004190714000000154a774613011642113e4f3a0f364b2a0b264922091e471a8917455187050237858a00868382437e817a41767f723f6e7d6a3d665c623b5e4e5a395618500c4c5248750333447340103c355979577b4d320d2e,0x2053220b240d260f28112a672c6f2e7134730815513738763a793c7b3e7d4000427f442d0141032b463f48294a3d4c274e7a3b09000000130589073558875a335c855e3160836623682f6a636c5f6e5b706b7274324d064904457c437e19801b821d841f862188258a4f0a4b0c470e021017123914577769166518611a5d1c591e753052367850626d6481,0x33367132312e6f2a2f266d082d5a6b1e2b0669142910670c278a65862582637e237a617621725f6e1f6a5d661d6222041b0716000000174c7948150318441340513c11384f340d284b240b20491c0919475389054539870a028885840080837c4378817441707f6c3f685e643d60505c3b581a520e4e544a774635017542123e733a375b7b597d0f304d2c,0x240d260f28112a132c692e7130733675081753393a783c7b3e7d407f42024481012f0343462d48414a2b4c3f4e29507c3d0b00000015050907375a895c355e8760336285646f6a316c656e61705d726d7476344f064b04477e00801b821d841f862188238a270a510c4d0e4910451219143b1659796b18671a631c5f1e5b207722553254387a5266836825,0x73343330712c31286f082f5c6d202d066b162b12690e290a678827846580257c637823746170216c5f681f6424041d0718000000194e7b4a17461a011542533e133a513611324d260d224b1e0b1b49550905473b890c458a87860282857e007a83764372816e416a60663f62525e3d5a1c541050564c7948370377441440753c3538395d7d5b7f4f2e0f2a,0x28112a132c152e6b3073327538770819553b3c7a3e7d407f42814445018303314600482f4a434c2d4e41502b527e3f0d00000017050b07395c095e37608962356487667168856e677063725f746f76783651064d04498002821d841f862188238a250a290c530e4f104b1247141b163d185b7b6d1a691c651e61205d22792457260f34563a7c546a276c33,0x3532732e332a7108315e6f222f066d182d146b102b0c698a29866782277e657a25766372236e616a216626041f071a0000001b507d4c19481c0317445540153c5338133451300f244d200d1d4b570b05493d090e470a898845848780027c857800748370436c6268416454603f5c1e561252584e7b4a394679011642773e373a75363b5f7f5d81112c4f28,0x2c152e17306d327534773a79081b573d3e7c407f4281448301470385463348024a314c004e2f5043522d5480410f00000019050d073b5e0b603962096437668968736a876c29726574617671787a3853064f044b8245841f862188238a250a270c2b0e551051124d1449161d183f1a5d7d6f1c6b1e672063225f247b265928112a1336583c7e566e357069,0x7530352c73083360712431066f1a2f166d122d0e6b0a2b8869842980677c277865742570636c2368280421071c0000001d527f4e1b4a1e4619015742173e553a15365332132e4f220f1f4d590d054b3f0b10490c098a47868982457e877a02768572006e646a43665662415e205814545a507d4c3b487b0318447940393c773837343d61815f83512a1126,0x3019326f347736793c7b081d593f407e4281448301850349468748354a454c334e0250315200542f568243110000001b050f073d600d623b640b663968096a756c896e2b7037766378737a7c3a550651044d8447862188238a250a270c290e2d10571253144f164b181f1a411c5f7f711e6d206922652461267d285b2a132c152e17385a3e8058726b7467,0x372e7508356273263306711c31186f142f106d0c2d8a6b862b82697e297a67762772656e256a2a0423071e0000001f5481501d4c20481b0359441940573c173855341530532c11214f5b0f054d410d124b0e0b0a498809844780897c457887740270666c006858644360225a16565c527f4e3d4a7d461a017b423b3e793a393677323f6383618513285124,0x34713679387b3e7d081f5b414280448301850387464b48894a374c474e355045523354025631588400130000001d0511073f620f643d660d683b6a0b6c776e09702d7239746d7a757c7e3c570653044f864988238a250a270c290e2b102f125914551651184d1a211c431e618173206f226b24672663287f2a5d2c152e173019321b3a5c40825a76697865,0x7708376475283506731e331a711631126f0e2f0a6d882d846b802b7c697829746770276c2c04250720000000215683521f4e224a1d465b011b42593e193a57361732552e152a515d11054f430f144d100d0c4b8a0b864982097e477a89764572686e026a5a660062245c18585e5481503f4c7f481c037d443d407b3c3b3879343930416585638753261323,0x387b3a7d407f08215d434482018503874689484d4a094c394e49503752475435564558335a8602150000001f051307416411663f680f6a3d6c0d6e79700b722f743b766f786b7e803e5906550451884b8a250a270c290e2b102d1231145b165718531a4f1c231e00206383752271246d266928652a812c5f2e173019321b341d36733c5e42845c7a677c77,0x3966772a37067520351c731833147110310c6f8a2f866d822d7e6b7a2b766972296e2e04270722000000235885542150244c1f485d031d445b401b3c593819345730176a55281305510011164f120f0e4d0a0d884b840b80497c097847740870456c5c680264265e1a5a60568352414e814a1e467f013f427d3e3d3a7b363b32792c43678765891525535f,0x3c7f428108235f0001840387468948094a4f4c0b4e3b504b52395449563758475a355c8845170000002105150743661368416a116c3f6e0f707b720d7431763d78717a6d7c69405b065704538a4d0a270c290e2b102d122f1433165d18591a551c511e252002226585772473266f286b2a672c832e613019321b341d361f38753a7d3e6044865e7e798082,0x792c39067722371e751a35167312330e710a31886f842f806d7c2d786b742b703004290724000000255a87562352264e214a5f461f015d421d3e5b3a1b365932192e572a172753021318511411104f0c0f8a4d860d824b7e0b7a49766c72476e5e6a456628601c5c625885544350834c2048810341447f403f3c7d383d347b083b68006989670955611505,0x4483082561020386468948094a0b4c514e0d503d524d543b564b58395a495c375e8a4719000000230517070068156a436c136e417011727d740f7633783f7a737c6f7e6b807b065904550a4f0c290e2b102d122f14311635185f1a5b1c571e532027224524678779267528712a6d2c692e853063321b341d361f38213a773c7f3e8140620188608284425d,0x3b0679243920771c371875143510730c338a718631826f7e2f7a6d762d7232042b0726000000275c895825542850234c614821035f441f405d3c1d385b341b30592c19295763151a53161312510e110a4f880f844d800d7c4b786e744970606c47682a621e5e645a87560052854e224a834643018142413e7f3a3f367d083d6a7b2e026b09690b17055545,0x8276345468848094a0b4c0d4e53500f523f544f563d584d5a3b5c4b5e39600a491b00000025051907026a176c006e1570437213747f761178357a417c757e71806d827d848604570c510e2b102d122f1431163318371a611c5d1e592055222924472669897b28772a732c6f2e6b30873265341d361f38213a233c793e81408301854264038a62445f065b,0x7b263b22791e391a77163712750e350a738833847180317c6f782f7434042d0728000000295e095a27562a52254e634a2346610121425f3e1f3a5d361d325b2e1b2b59651905551815145310130c518a11864f820f7e4d7a70764b72626e496a2c642060665c895802548750244c8548000383444340813c41387f083f6c7d303d06456d0b6b0d5747171c,0x6547488a4a0b4c0d4e0f5055521154415651583f5a4f5c3d5e4d603b620c4b1d00000027051b07456c196e02701772007415768178137a377c437e778073826f847f868801610e53102d122f1431163318351a391c631e5f205b2257242b2649286b097d2a792c752e71306d32893467361f38213a233c253e7b40834285038708294466460a64065d0459,0x3d247b203b1c791839147710370c758a35867382337e717a317636042f072a0000002b600b5c295847542750654c2548630323446140213c5f381f345d301d2d5b671b2c594917165512150e530a1388518411804f7c72784d7464704b6c2e662262685e095a45568952264e874a024685010042833e433a8108416e7f323f067d28056f0d6d0f191e571a,0x4a0a4c0d4e0f501152575413564358535a415c515e3f604f623d640e4d1f00000029051d07476e1b704572197402761778837a157c397e00807982758471868188040363065f122f1431163318351a371c3b1e652061225d2459262d284b2a6d0b7f2c7b2e773073326f3409366938213a233c253e27407d428544874689082b678a0168480c66495b1055,0x7d223d1e7b1a3b167912390e770a378875843580737c3378380431072c0000002d620d5e2b5a2e562952674e274a654625016342233e613a21365f321f2f5d691d055b4b1b2057141710550c158a53861382517e747a4f7666724d6e306824646a600b5c475809542850894c4548870302448540003c83084370813441067f2a3f2649710f6f11591c1918,0x4e0f501152135459561558005a555c435e5360416251643f66104f210000002b051f0749701d7247741b764578197a857c177e3b8002827b8477867388838a0a46650661045d163318351a371c391e3d20672263245f265b282f2a4d2c6f0d812e7d307932753471360b386b3a233c253e274029427f448701894809082d694b4c0c036a4a0e6812571431,0x3f207d1c3d187b143b10790c398a77863782757e357a3a0433072e0000002f640f602d5c30582b546950294c6748270365442540633c2338613421315f6b1f055d4d1d225b1e1912570e170a558815845380767c517868744f70326a26666c620d5e495a0b562a52094e474a894645018742023e8508007283364306812c41287f244b731171131b1a5916,0x52135415565b58175a025c575e006055624364536641681251230000002d0521074b721f7449761d78477a1b7c877e19803d8245847d867988758a850a0c48670663045f14591a371c391e3b203f226924652661285d2a312c4f2e710f83307f327b34773673380d3a6d3c253e274029422b4481018903094a0b082f6b4d4e0e5011466c4c106a16331835,0x7f1e3f1a7d163d127b0e3b0a798839847780377c3c04350730000000316611622f5e325a2d566b522b4e694a294667012742653e253a63362333616d21055f4f1f245d201d1c5910190c578a17865582787e537a6a765172346c28686e640f604b5c0d582c540b50494c09484703894445408708027485380006832e432a812641224d751373155b181b14,0x5617585d5a195c455e59600262576400665568436a1453250000002f0523074d7421764b781f7a497c1d7e89801b823f8447867f887b8a770a870c0e4a6906650461165b18351e3b203d2241246b266728632a5f2c332e51307311853281347d367938753a0f3c6f3e274029422b442d01830309460b4c0d08316d4f501052135415486e4e126c1a371c39,0x411c7f183f147d103d0c7b8a3b867982397e3e04370732000000336813643160345c2f586d542d506b4c2b48690329446740273c65382535636f2305615121265f221f1e5d1a1b0e590a198857847a80557c6c785374366e2a6a706611624d5e0f5a2e560d524b4e0b4a49460901474289084576873a02068530002c8328432481204f771575171d165b12,0x5a5f5c1b5e47605b62456459660268576a006c165527000000310525074f7623784d7a217c4b7e1f8009821d8441864988818a7d0a790c890e104c6b06670463185d1a371c39223f2443266d28692a652c612e353053327513873483367f387b3a773c113e714029422b442d012f0385460b480d4e0f08336f5152125415561758194a7050146e1e3b203d,0x811a41167f123f0e7d0a3d887b843b804004390734000000356a15663362365e315a6f562f526d4e2d4a6b462b016942293e673a27376571250563532328612421205f1c1f185b0c1b8a59867c82577e6e7a557638702c6c726813644f60115c30580f544d500d4c4b480b03494409084778893c45068732022e852a00268322431e51791777195d141d10,0x5e1d6049625d6447665b68456a596c026e185729000000330527075178257a4f7c237e4d8021820b841f8643884b8a830a7f0c7b0e0910124e6d066904651a5f1c391e3b203d2600286f2a6b2c672e633037325534771589368538813a7d3c793e134073422b442d012f03314687480d4a0f5011083571535414561758195a1b5c614c72521670223f2441,0x4318811441107f0c3f8a7d863d8242043b0736000000376c176835643860335c715831546f502f4c6d482d036b442b40693c2939677327056555252a63262322611e211a5f161d0a5b887e845980707c57783a722e6e746a15665162135e325a11564f520f4e4d4a0d464b010b08497a093e470689344530872c022885240020831c537b19791b1f125d0e,0x624b645f6649685d6a476c5b6e45701a592b00000035052907537a277c517e25804f8223840d862188008a4d0a850c810e7d100b1214506f066b04671c611e3b203d223f24412a712c6d2e693065323934573679170938873a833c7f3e7b40154275442d012f0331463348894a0f4c11521308377355561658195a1b5c1d5e63601f4e7454187226432802,0x83164312810e410a7f883f8444043d0738000000396e196a37663a62355e735a33567152314e6f4a2f466d012d426b3e2b3b697529056757272c652825246320231c611821145d8a80865b82727e597a3c743070766c176853641560345c1358515411504f4c0f484d030d084b7c0b40490609364732892e452a87260222851e001a557d1b7b1d5f101f0c,0x6661684b6a5f6c496e5d7047721c5b2d00000037052b07557c297e53802782518425860f88238a020a4f0c870e83107f120d14165271066d04691e63203d223f2441264328002e6f306b3267343b3659387b190b3a893c853e81407d42174477012f0331463348354a094c114e1354150839755758185a1b5c1d5e1f60656221644d5076561a742a452c73,0x148310430c818a418601043f073a0000003b701b6c39683c643760755c355873543350714c31486f032f446d402d3d6b772b056959292e672a27266522251e631a2316611282885d8474805b7c3e763272786e196a55661762365e155a53561352514e114a4f460f084d7e0d424b060b3849340930472c892845248720021c8518577f1d7d1f210e5f0a,0x6a4d6c616e4b705f7249741e5d2f00000039052d07577e2b805582298453862788118a250a450c510e8910851281140f16185473066f046b2065223f2441264328002a022c47326d3469363d385b3a7d1b0d3c093e874083427f441901790331463348354a374c0b4e1350155617083b77595a1a5c1d5e1f602162676423664f68635278581c762e753071,0x8512000e830a4388030441073c0000003d721d6e3b6a3e663962775e375a75563552734e334a714631016f422f3f6d792d056b5b2b30692c292867242720651c2518631423105f8676825d7e407834747a701b6c576819643860175c555815545350134c514811084f800f444d060d3a4b360b32492e092a47268922451e871a021659811f7f21610c848a,0x6e63704d7261744b76205f310000003b052f0759802d8257842b865588298a130a270c470e531009128714831611181a56750671046d22672441264328002a022c452e493077366b383f3a5d3c7f1d0f3e0b408942854481011b037b463348354a374c394e0d501552175819083d795b5c1c5e1f602162236469662568516a656c4f547a5a1e783273346f,0x210850c008a460443073e0000003f741f703d6c40683b647960395c775837547550354c73483303714431416f7b2f056d5d2d326b2e2b2a69262922671e271a65162512630e78845f80427a36767c721d6e596a1b663a62195e575a17565552154e534a1308518211014f060f3c4d380d344b300b2c492809244720891c451887145b83218123860a6188,0x724f7463764d782261330000003d0531075b822f8459862d88578a2b0a150c290e491055120b1489168518131a1c58770673046f2469264328002a022c452e47304b327934753a413c5f3e811f11400d420944870183031d467d48354a374c394e3b500f521754195a1b083f7b5d5e1e602162236425666b68276a536c676e517065567c5c207a3671386d,0x870e020a4825000704000000417621723f6e426a3d667b623b5e795a39567752374e754a354673013343717d31056f5f2f346d302d2c6b282b246920291c671827146510880c6140447c38787e741f705b6c1d683c641b60595c195857541750554c1582538413035106113e4f3a0f364d320d2e4b2a0b264922091e471a891645125d85238308638a7a86,0x7665784f7a2463350000003f0533075d8431865b882f8a590a2d0c170e2b104b1257140d160918871a151c1e5a7906750471266b28002a022c452e473049324d347b367738733e6140832113420f440b01890385461f487f4a374c394e3b503d52115419561b5c1d08417d5f6020622364256627686d6a296c556e69705372677451587e5e227c3a6f3c43,0x450c4a04020742000000277823744170446c3f687d643d607b5c3b5879543950774c374875033500737f3305716131366f322f2e6d2a2d266b222b1e691a291667128a0e650a017e3a7a437621725d6e1f6a3e661d625b5e1b5a59561952574e17085586154653061340513c11384f340f304d2c0d284b240b20491c0918471489105f872585807c886384,0x7a517c266537000000410535075f8633885d8a310a5b0c2f0e19102d124d1459160f180b1a891c171e205c7b06770473286d2a022c452e473049324b344f367d38793a753c71428523154411010d0309468748214a814c394e3b503d523f5413561b581d5e1f08437f6162226425662768296a6f6c2b6e57706b72557469765378675a8060247e3e004063,0x4c29450744000000007a25764372016e416a7f663f627d5e3d5a7b563b52794e394a774637027581350573633338713431306f2c2f286d242d206b1c2b1869140a10670c7e8a3c7c827823745f70216c40681f645d601d5c5b581b54595019085788174855061542533e133a513611324f2e0f2a4d260d224b1e0b1a49160912470e618904872765860380,0x7e286739000000430537076188358a5f0a330c5d0e31101b122f144f165b18111a0d1c091e1920225e7d067904752a6f2c452e473049324b344d3651387f3a7b3c773e73400200170113030f460b48894a234c834e3b503d523f54415615581d5a1f6021088081636424662768296a2b6c716e2d7059726d7457766b78557a697c535c8262262542654487,0x470701000000027c277800740370436c816841647f603f5c7d583d547b503b4c79483945778337057565353a73363332712e312a6f262f226d1e2d1a6b160c12690e800a6788847a25766172236e426a21665f621f5e5d5a1d565b521b08598a194a570617445540153c533813345130112c4f280f244d200d1c4b180b1449104e04630929892b46823e7e,0x693b00000000053907638a370a610c350e5f1033121d14311651185d1a131c0f1e0b201b2224607f067b04772c712e473049324b344d364f38533a813c7d3e7940754245446703154611480d4a094c254e85503d523f5441564358175a1f5c21622308028365662668296a2b6c2d6e73702f725b746f7659786d7a577c6b7e55802a5e8464288201892719,0x3000000457e297a02764672006e836a43668162415e7f5a3f567d523d4e7b4a3b47798539057767373c753835347330332c712831246f202f1c6d180e146b10820c698a4884277863742570446c2368616421605f5c1f585d541d085b0a1b4c590619015742173e553a15365332132e512a11264f220f1e4d1a0d164b1250044907650b2b092d4080867c,0x2053b07650a390c630e3710611235141f163318531a5f1c151e11200d221d24266281067d04792e733049324b344d364f38513a553c833e7f407b427744470169030948134a0f4c0b4e275087523f5441564358005a195c215e2364250884856768286a2b6c2d6e2f70757231745d7671785b7a6f7c597e6d8057822c6b3d6086662a29451b4617,0x47802b7c457848740270856c006883644360815c41587f543f507d4c3d097b873b057969393e773a37367532352e732a33267122311e6f1a10166d12840e6b0a4a86428265762772016e256a63662362615e215a5f561f085d0c1d4e5b061b0359441940573c173855341530532c1328512411204f1c0f184d1452044b074649670d2d0b2f887e297a] (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem tri_163 : ∃ τ : Fin 163 → Equiv.Perm (Fin 163), TriRot (fun i j => i ≠ j ∧ i.val + 1 ≠ j.val ∧ j.val + 1 ≠ i.val) τ :=
  CycNineteen.pathRows 163 [0x943b969d98509a0275659c619e5da059a2550a510c730e4f108f12911493169518971a631c6b1e6d206f2671089b4d292a742c772e79307b327d3439367f381d3a353c1b3e33401942314417462f48154a782b99058b0727038952255487562358855a215c835e6960816211641f665f685b6a576c536e6770722449064504417a3d7c377e9f80a18209840b860d880f8a138c4b8e479043923f224e28764c2d8d0000,0x4c542d03a04e944a50467542273e733a98367132252e6f2a23266d22211e6b1a1f1669121d0867521b0a6506199a63961792618e158a5f8613825d7e117a5b760f72596e0d6a57660b62555e095a0e04a1079d4877449b409e3c99384d3497304b2c952849249320471c911845148f10430c8da2419f8b4f3f05892b3d90878c3b8885843980837c3778817435707f6c33687d643160565c2f58295379517b9c000000,0x989f9a2d9c5177679e63a05fa25b0a570c530e75100012911493169518971a991c651e6d206f22712873089d4f2b2c762e79307b327d347f363b38813a1f3c373e1d4035421b4433461948314a174c7a2f8f058d0729528b5427568958255a875c235e85606b62836413662168616a5d6c596e5570697274264b064704437c3f7e3980a18209840b860d880f8a118c158e4d904992459441963d24502a784e0000009b,0x2f52a250964c014877442940753c9a3873342730712c25286f2423206d1c21186b141f0869541d0c67061b9c659819946390178c618815845f80137c5d7811745b700f6c59680d6457600b5c107d09079ea179469d42a03e9b3a4f3699324d2e972a4b269522491e931a47169112450e8f0a43518d0041058b2d3f92898e3d8a87863b82857e397a83763772816e356a7f663362585e315a4e562b557b530000009f4a,0xd740b720970066e9f6c9a6a9b689966976495629360915e8f5c8d5a8b58895687548552835581017f507d4e7b4c794a77487546734471426f406d3e6b3c693a67386536633461325f305d2e5b2c592a572807220220001e4f1c4d1a4b184916471445124310410e3f0c3d0a3ba239a0379e35a1339c319d2f962d942b922990278e258c238a21881f861d841b821980177e157c137a11780f76985108000000265324,0x799e779c759a739871966f946d926b90698e678c658a638861865f845d825b80597e577c557a08785176027400724f704d6e4b6c496a47684566436441623f603d5e3b5c395a37583556335431522f032d012707254a234821461f441d421b40193e173c153a133811360f340d320b30092ea12c9f2a9d289b26992497229520931e911c8f1a8d188b16891487128510830e810c7f0a7da27ba0534c0000002b50294e,0x31762f742d722b70296e276c256a236821661f641d621b60195e175c155a135811560f540d520b030901a1509f4e9d4c9b4a994897469544934291408f3e8d3c8b3a893887368534833281307f2e7d2c7b2a7524732271206f1e6d1c6b1a691867166514631261105f0e5d0c5b0a59a257a0559e5308519a029800964f944d924b90498e478c458a438841863f843d823b80397e377c357a3378040000009c79287726,0xb9c099aa1989f969d949b929990978e958c938a91888f868d848b828980877e857c837a81787f767d747b727970776e756c736a71686f666d646b626960675e655c635a61585f565d545b52590357015504024a004805464d444b424940473e453c433a41383f363d343b323930372e352c332a31282f262d242b222920271e251c231a21181f161d141b121910170e150c130a11a20fa00d9e0000004f50534e514c,0x3730352e332c312a2f2804262b2429222720251e231c211a1f181d161b1419121710150e130c110a0fa20da00b9e329ca19a9f989d969b9499929790958e938c918a8f888d868b8489828780857e8305817a7b7479727770756e736c716a6f686d666b6469626760655e635c615a5f585d565b545952570355015350514e024c004a4f484d464b4449424740453e433c413a3f383d363b34390000002d7c067f787d76,0x7d51054707790c450e771043127514411673183f1a251c3d1e632071221b24172613280f2a232c2e769b06970493368f38893a573c593e5b405d425f44614665489d4a994c954e91508d015503a2520b312158155a115c0d5e2f60a1624b644d664f68006a026c1f6e277029722b782d74539f7b7c307e33803582378439868b883b8a6f8c878e6d9085926b9483966998819a679c347f49000000a07a329e541d5619,0x559a33965392568e518a9f8602829d7e007a9b764f72996e4d6a97664b62955e495a935747a19105457d8f4c43488d4441408b3c3f3889343d30872c3b2885243920831c121881149e107f0c58a0509ca2982f8c03882d8477802b7c757829747370276c716825646f08230e6d5c21066b521f01694e1d4a67461b42653e193a63361732612e152a5f2613225d1e111a5b1660045907540000007b0f350d3731947990,0x549077b0e47107912451477164318751a411c271e3f20652273241d261928152a112c252e30789d0699049538913a8b3c593e5b405d425f4461466348674a9f4c9b4e975093018f0357527f540d3323561f5c135e0f60316209644d664f68006a026c516e217029722b742d7a2f0855a17d7e32803582378439863b888d8a3d8c718e89906f9287946d9685986b9a839c699e36814b0000005376a27c34a0581b5a17,0x359855945890538ca18851849f80027c9d7800749b704f6c99684d6497604b5c955949099305477f914e454a8f4643428d3e413a8b363f32892e3d2a87263b22851e141a8316a012810e5aa2019e0a9a3396528a2f8679822d7e777a2b767572296e736a2766710825106f5e23066d5421036b501f4c69481d4467401b3c653819346330172c612815245f20131c5d1862045b0756000000579c7d11370f397b92318e,0x77d1049127b1447167918451a771c431e29204122672475261f281b2a172c132e2730327a9f069b04973a933c8d3e5b405d425f4461466348654a694ca14e9d50990195039152595481560f352558215a1d60116233640b664f68006a026c516e537023722b742d762f7c310857097f803482378439863b883d8a8f8c3f8e73908b92719489966f98879a6d9c859e6ba038834d00000055054b780a7e36a25c195e15,0x57965a92558e098a5386a182517e9f7a02769d72006e9b6a4f6699624d5e975b4b0b950549819350474c914845448f40433c8d3841348b303f2c89283d248720161c8518a21483105c0a03a00c9c35987d9431887b842f80797c2d7877742b70756c296873082712716025066f5623526d01214e6b4a1f4669421d3e673a1b366532192e632a17266122151e5f1a64045d0758000000599e379a7f1339113b3390548c,0x124b147d1649187b1a471c791e45202b22432469267728212a1d2c192e15302932347ca1069d04993c953e8f405d425f4461466348654a674c6b4e09509f019b03975293545b5683581137275a235c1f5e1b6435660d68006a026c516e5370557225742d762f78317e3308590b8182368439863b883d8a3f8c918e419075928d9473968b98719a899c6f9e87a06da23a854f00000057054d077f7a0c80380a60176213,0x5c9457900b8c558809845380a17c51789f7402709d6c00689b644f60995d4d0d97054b839501494e934a47469142453e8f3a43368d32412e8b2a3f268922181e871a0a1685125e0c52a20e9e379a7f9635927d8631827b7e2f7a79762d72776e2b6a7508291473622706715825546f0323506d4c21486b441f40693c1d3867341b30652c192863241720611c66045f075a0000005ba0399c599881153b133d568e338a,0x167f184b1a7d1c491e7b2047222d2445266b28792a232c1f2e1b3017322b34367e09069f049b3e974091425f4461466348654a674c694e6d500b01a1039d52995495565d58855a1339295c255e21601d6219680f6a026c516e53705572577427762f78317a338035085b0d838438863b883d8a3f8c418e9390439277948f9675988d9a739c8b9e71a089a26f0a3c870000000059054f0781144d7c0e823a0c64156637,0x59920d8e578a0b865582097e537aa17651729f6e026a9d6600629b5f4f0f99054d8597034b50954c494893444740913c45388f3443308d2c41288b241a20891c0c188714600e540a10a0399c81983794589033847d80317c7b782f7479702d6c77082b1675642906735a2756715225016f4e234a6d4621426b3e1f3a69361d32672e1b2a65261922631e680461075c0000005da23b9e5b9a5e9683173d153f358c7f88,0x1a4d1c7f1e4b207d2249242f2647286d2a7b2c252e21301d3219342d3638800b06a1049d409942934461466348654a674c694e6b506f010d0309529f549b5697585f5a875c153b2b5e276023621f641b66176c516e53705572577459762978317a337c358237085d0f85863a883d8a3f8c418e43909592459479969198779a8f9c759e8da073a28b0a710c3e89020000005b05000783164f18817e10843c0e68396a11,0xf90598c0d8857840b80557c09785374a170516c9f6802649d6100119b054f8799524d01974e4b4a95464942933e473a913645328f2e432a8d261c228b1e0e1a89166210560c12a23b9e839a39965a92378e7f82337e7d7a31767b722f6e79082d1877662b06755c2958735427037150254c6f4823446d40213c6b381f3469301d2c67281b2465206a0463075e0000005f0a3da05d9c60985b9485193f1741818a3586,0x1e81204d227f244b263128492a6f2c7d2e273023321f341b362f383a820d0609049f429b4495466348654a674c694e6b506d0171030f520b54a1569d58995a615c895e173d2d602962256421661d68196a3b705572577459765b782b7a337c357e378439085f1187883c8a3f8c418e43904592979447967b98939a799c919e77a08fa2750a8d0c730e408b510000005d0502078518001a831c4f8012863e106c136e53,0x5b8e0f8a59860d82577e0b7a55760972536ea16a51669f6302139d0500899b544f0399504d4c97484b449540493c933847349130452c8f281e248d20101c8b186412580e140a3da0859c3b985c943990838c35807f7c33787d7431707b082f1a79682d06775e2b5a755629527301274e714a25466f42233e6d3a21366b321f2e692a1d2667226c04650760000000610c3fa25f9e629a5d961192871b41194337888184,0x224f2481264d28332a4b2c712e7f302932253421361d38313a3c840f060b04a1449d469748654a674c694e6b506d016f03735211540d5609589f5a9b5c635e8b60193f2f622b64276623681f6a1b6c3d6e157459765b785d7a2d7c357e378039863b086113898a3e8c418e439045924794999649987d9a959c7b9e93a079a2910a770c8f0e7510428d530000005f055107871a021c851e002083821488401270557257,0x118c5b880f8459800d7c57780b745570096c5368a16551159f05028b9d5600529b014f4e994a4d4697424b3e953a49369332472e912a20268f22121e8d1a66145a10160c3fa2879e3d9a5e963b92858e398a817e357a7f7633727d08311c7b6a2f0679602d5c77582b5475032950734c2748714425406f3c23386d3421306b2c1f2869246e04670762000000630e410a61a0649c5f9813945d90891d431b4583863782,0x2683284f2a352c4d2e733081322b34273623381f3a333c3e8611060d0409469f48994a674c694e6b506d016f037152755413560f580b5aa15c9d5e65608d621b4131642d662968256a216c1d6e3f70177257785d7a5f7c2f7e378039823b883d0863158b8c408e43904592479449969b984b9a7f9c979e7da095a27b0a930c790e91107712448f5500000061055307891c511e8720022285240084168a42147459765b,0x5d8a11865b820f7e597a0d7657720b6e556a09675317a105518d9f5802549d0300509b4c4f4899444d40973c4b3895344930932c2228912414208f1c68165c12180e410a89a03f9c60983d9487903b8c8588377c817835747f08331e7d6c31067b622f5e795a2d5677522b01754e294a73462742713e253a6f3623326d2e212a6b2670046907640000006510430c63a2669e619a15965f92138e8b1f451d4739848380,0x2a002c372e4f30753283342d362938253a213c353e408813060f040b48a14a9b4c694e6b506d016f037152735477561558115a0d5c095e9f6067628f641d4333662f682b6a276c236e1f704172197459765b7c617e318039823b843d8a3f0865178d8e42904592479449964b989d9a4d9c819e99a07fa2970a7d0c950e7b1093127914469157000000630555078b1e532089225124872602288586188c4416785d7a5f,0x13885d8411805b7c0f7859740d70576c0b6955190905538fa15a51569f5202019d4e004a9b464f42993e4d3a97364b32952e242a93261622911e6a185e141a10430c8ba2419e629a3f9689923d8e878a3b86837a3776810835207f6e33067d6431607b5c2f5879542d0377502b4c754829447340273c713825346f30232c6d2872046b07660000006712450e650a68a0639c1798619415905f8c8d21471f498582397e,0x2e39300032773485362f382b3a273c233e3740428a150611040d4a094c9d4e6b506d016f037152735475567958175a135c0f5e0b60a162696491661f453568316a2d6c296e2570217243741b765b785d7a5f8033823b843d863f8c410867198f904492479449964b984d9a9f9c4f9e83a09ba2810a990c7f0e97107d1295147b16489359000000650557078d2055228b2453268928512a872c02881a8e46187c617e63,0x5f8613825d7e117a5b760f72596e0d6b571b0b055591095c5358a15451039f50024c9d4800449b404f3c99384d349730262c9528182493206c1a60161c12450e8d0a43a0649c41988b943f90898c3d888784397883083722817035067f6633627d5e315a7b562f5279012d4e774a2b467542293e733a27367132252e6f2a74046d076800000069144710670c6aa2659e199a63961792618e158a8f2349214b3b80857c,0x32023479368738313a2d3c293e25403942448c170613040f4c0b4e9f506d016f0371527354755677587b5a195c155e11600d6209646b6693682147376a336c2f6e2b702772237445761d785d7a5f7c617e63843d863f88418e4308691b9192469449964b984d9a4f9ca19e00a085a29d0a830c9b0e811099127f1497167d184a955b000000670559078f2257248d2655288b2a532c892e51303b8a1c90481a80658235,0x15845f80137c5d7811745b700f6d591d0d0557930b5e555a09565352a101514e9f4a02469d42003e9b3a4f369932282e972a1a2695226e1c62181e1447108f0c45a2669e439a8d9641928b8e3f8a89863d828508392483723706816835647f60335c7d5831547b032f50794c2d4877442b40753c293873342730712c76046f076a0000006b164912690e6c0a67a01b9c659819946390178c618891254b234d877e3b7a,0x367b38893a333c2f3e2b4027423b44468e19061504114e0d50a1016f037152735475567758795a7d5c1b5e176013620f640b666d68956a2349396c356e31702d722974257647781f7a5f7c617e638065826788418a439045086b1d939448964b984d9a4f9c009e09a002a2870a9f0c850e9d1083129b14811699187f1a4c975d00000069055b07912459268f28572a8d2c552e8b3053323d34518c1e924a1c8437863f,0x6182157e5f7a13765d72116f5b1f0f0559950d60575c0b58555409035350a14c51489f4402409d3c00389b342a30992c1c289724701e641a20164912910e470a68a0459c8f9843948d90418c8b883f8489803b2685743906836a37668162355e7f5a33567d5231017b4e2f4a79462d42773e2b3a75362932732e780471076c0000006d184b146b106e0c69a21d9e679a1b966592198e638a178693274d254f3d7c8708,0x3a8b3c353e31402d4229443d4648901b06170413500f0109037152735475567758795a7b5c7f5e1d601962156411660d686f6a976c254b3b6e377033722f742b762778497a217c617e6380658267846986398c459247086d1f95964a984d9a4f9c009e02a00ba2510a890ca10e87109f1285149d1683189b1a811c4e995f0000006b055d0793265b28912a592c8f2e57308d3255343f3653387d8e20944c1e88418a43,0x1780617c15785f7413715d2111055b970f62595e0d5a57560b525501094e534aa14651429f3e023a9d362c329b2e1e2a99267220661c22184b149310490c6aa2479e919a45968f92438e8d8a41868b823f7e87763b06856c396883643760815c35587f5433037d50314c7b482f4479402d3c77382b3475307a0473076e0000006f1a4d166d12700e6b0a1fa0699c1d9867941b90658c1988638495294f270089083d28,0x3e374033422f442b463f484a921d061904150111030b52735475567758795a7b5c7d5e81601f621b64176613680f6a716c996e274d3d703972357431762d78297a4b7c237e63806582678469866b883b8a439449086f2197984c9a4f9c009e02a051a20d0a530c8b0e09108912a11487169f18851a9d1c831e509b610000006d055f0795285d2a932c5b2e913059328f3457364138553a7f3c8d9022964e208c458e47,0x637e177a617615735f2313055d9911645b600f5c59580d5457030b50554c09485344a140513c9f382e349d30202c9b287422681e241a4d1695124b0e6c0a49a0939c4798919445908f8c43888d8441808b083d06876e3b6a85663962835e375a815635527f01334e7d4a31467b422f3e793a2d3677327c04750770000000711c4f186f1472106d0c21a26b9e1f9a69961d92678e1b8a65861982972b0029023f2a8978,0x42354431462d48414a4c941f061b04170313520d5475567758795a7b5c7d5e7f60836221641d661968156a116c736e9b70294f3f723b74377633782f7a2b7c4d7e25806582678469866b886d8a3d8c458e47087123999a4e9c009e02a051a2530a0f0c550e8d100b128b1409168918a11a871c9f1e8520019d630000006f056107972a5f2c952e5d3093325b3491365938433a573c813e8f403992249850229049964b,0x197c63781775612515055f9b13665d62115e5b5a0f5659520d01574e0b4a55460942533ea13a30369f32222e9d2a76246a20261c4f1897144d106e0c4ba2959e499a93964792918e458a8f8643828d08412c89703d6c87683b648560395c83583754810335507f4c33487d4431407b3c2f3879347e04770772000000731e001a711674126f0e230a6da0219c6b981f9469901d8c67881b846580992d022b518b7a3f06,0x4633482f4a434c4e9621061d04195215540f567758795a7b5c7d5e7f608162856423661f681b6a176c136e75709d722b0041743d763978357a317c2d7e4f802782678469866b886d8a6f8c3f8e479049924b259b9c509e02a051a2530a550c110e57108f120d148d160b188b1a091c891ea1208722039f6500000071056307992c612e97305f3295345d3693385b3a453c593e834091423b443794269a0124984d0873,0x657a197763271705619d15685f6413605d5c11585b540f0359500d4c57480b445540093c3238a13424309f2c78266c22281e001a99164f12700e4d0a97a04b9c959849949390478c918845848f08432e8d7c3f6e896a3d6687623b5e855a395683523701814e354a7f4633427d3e313a7b3680047907740000007520021c731876147110250c6fa2239e6d9a21966b921f8e698a1d8667821b7e9b2f512d5341068b72,0x4a314c454e049823061f9d1b5417561158795a7b5c7d5e7f608162836487662568216a1d6c196e157077729f742d0243763f783b7a377c337e2f800082298469866b886d8a6f8c718e419049924b944d9a4f9e01a051a2530a550c570e1310591291140f168f180d1a8d1c0b1e8b200922892452a167000000730565079b2e63309932613497365f38953a5d3c473e5b40854293443d4639483596289c032608752750,0x1b7965291905639f176a616615625f5e135a5d5611525b010f4e594a0d4657420b3e343a09362632a12e7a286e242a20021c9b18001472104f0c99a24d9e979a4b969592498e938a4786910845308f7e43068b6c3f6889643d60875c3b58855439038350374c814835447f40333c7d3882047b07760000007722511e751a78167312270e710a25a06f9c23986d9421906b8c1f8869841d80677c9d31532f558d744170,0x4e4750019a250421981d561958135a7b5c7d5e7f608162836485668968276a236c1f6e1b7017727974a1762f514578417a3d7c397e3580318202842b866b886d8a6f8c718e739043924b944d964f9c000877a2530a550c570e591015125b1493161118911a0f1c8f1e0d208d220b248b26540969000000750567079d3065329b3463369938613a973c5f3e49405d42874495463f483b4a374c33062a9e5228299fa003,0x672b1b0565a1196c636817646160155c5f5813545d0311505b4c0f4859440d40363c0b38283409307c2a70262c22511e9d1a02167412000e9b0a4fa0999c4d9897944b90958c498893084732918045068f76416a8b663f62895e3d5a87563b528501394e834a37468142353e7f3a84047d077800000079245320771c7a1875142910730c27a2719e259a6f9623926d8e218a6b861f82697e1d7b9f3355315743728d6e,0x1049c270623a11f581b5a155c7d5e7f6081628364856687688b6a296c256e21701d7219747b7609783153477a437c3f7e3b803782338451862d886d8a6f8c718e7390759245944d964f98009e0208792b030c570e59105b1217145d169518131a931c111e91200f228f240d268d28560b6b000000770569079f3267349d3665389b3a633c993e61404b425f4489469748414a3d4c394e3550499a2ca0542aa2520a55,0x1d0567091b6e656a19666362175e615a15565f5213015d4e114a5b460f42383e0d3a2a360b327e2c72282e2453209f1c5118761402109d0c00a29b9e4f9a99964d92978e4b8a9508493493824706917845748d6841648b603f5c89583d5487033b50854c394883443740813c86047f077a0000007b265522791e7c1a77162b12750e290a73a0279c719825946f90238c6d8821846b801f7d692da1355733598f70436c,0x9e29062504215a1d5c175e7f608162836485668768896a8d6c2b6e277023721f741b767d780b7a3355497c457e41803d823984358653882f8a6f8c718e73907592779447964f98009a02a051087b2d090a54105b125d1419165f18971a151c951e13209322112491260f288f2a580d6d00000079056b07a13469369f38673a9d3c653e9b4063424d4461468b48994a434c3f4e3b5037014b03529c2ea2562c0c570e59,0x690b1d70676c1b6865641960635c1758615415035f50134c5d4811443a400f3c2c380d34802e532a30265522a11e091a781651129f0e020a9da0009c9b984f9499904d8c97084b3695844906937a4776917243668d62415e8b5a3f5689523d01874e3b4a85463942833e880481077c0000007d2857247b207e1c79182d1477102b0c75a2299e739a27967192258e6f8a23866d82217f6b2f1f05743759355b456e8f6a,0x62704235c1f5e19608162836485668768896a8b6c8f6e2d702972257421761d787f7a0d7c35574b7e478043823f843b863788558a318c718e73907592779479964998009a029c51a253087d2f0b0c560e59145f161b18611a991c171e97201522952413269328112a912c5a0f6f0000007b056d0709366b38a13a693c9f3e67409d4265444f4663488d4a9b4c454e41503d0139034d5254a02b9e300a582e105b125d,0x1f72696e1d6a67661b62655e195a635617526101154e5f4a13463c42113e2e3a0f368230762c322857240920551c7a185314a110510c9fa2029e9d9a00969b924f8e99084d3897864b06957c4978937447708f6443608d5c41588b543f0389503d4c87483b4485408a0483077e0000007f2a59267d22801e7b1a2f1679122d0e770a2ba0759c299873942790718c25886f8423816d3121056b0d0b395b375d916c4568,0x4255e21601b62836485668768896a8b6c8d6e91702f722b74277623781f7a817c0f7e37594d804982458441863d88398a578c338e73907592779479967b984b9a029c519e530a55087f310d0e58105b125d181d1a631c9b1e19209922172497261528952a132c932e5c11710000007d056f070b386d3a093c6b3ea14069429f4467460048654a8f4c9d4e475043013f033b524f5456a22d0629a0320c5a30145f1661,0x6b701f6c69681d6467601b5c6558195463031750614c15483e441340303c11388432782e342a59260b22571e7c1a55160912530ea10a51a09f9c02989d9400909b084f3a99884d06977e4b7a95764972936e45628f5e435a8d5641528b013f4e894a3d4687428c04850780000000812c5b287f2482207d1c31187b142f10790c2da2779e2b9a75962992738e278a718625836f3323056d0f21740d3b5d395f476a9166,0x6023621d6485668768896a8b6c8d6e8f70937231742d762978257a217c837e1180395b4f824b84478643883f8a3b8c598e35907592779479967b987d9a4d9c519e53a0550c570881330f105a125d145f16611c651e9d201b229b2419269928172a972c152e95305e13730000007f0571070d3a6f3c0b3e6d4009426b44a1466948024a674c914e9f504901450341523d540056580a2f062b0427a2340e5c3218631a1f,0x216e6b6a1f6669621d5e675a1b5665521901634e174a40461542323e133a86347a30362c5b280d2459207e1c57180b145510090c53a2a19e519a9f9602929d08003c9b8a4f0699804d7c97784b749570496c9160455c8f5843548d0341508b4c3f4889448e04870782000000832e5d2a812684227f1e331a7d1631127b0e2f0a79a02d9c77982b947590298c73882785713525056f1123766d720f3d5f3b6193684764,0x641f668768896a8b6c8d6e8f709172957433762f782b7a277c237e858013823b5d00844d864988458a418c3d8e5b903792779479967b987d9a7f9c4f9e53a055a2570e5908833511125c145f166118631a65209f221d249d261b289b2a192c992e17309732601575000000810573070f3c713e0d406f420b446d4609486b4a514c694e9350a1014b03475243543f5602585a0c31062d042962250a36105e341c211e67,0x6d6c21686b641f60695c1d5867541b036550194c424817443440153c88367c32382e5d2a0f265b22801e591a0d1657120b0e550a09a0539ca19851949f08023e9d8c00069b824f7e997a4d7697724b6e956a475e915a45568f5243018d4e414a8b46900489078400000085305f2c832886248120351c7f1833147d10310c7ba22f9e799a2d9677922b8e758a298773372705711325786f742370113f613d6349669362,0x68896a8b6c8d6e8f709172937497763578317a2d7c297e2580878215843d5f02864f884b8a478c438e3f905d92399479967b987d9a7f9c819e00a055a2570a59105b08853713145e166118631a651c671e23241f269f281d2a9d2c1b2e9b301932993462177700000083057507113e73400f4271440d466f480b4a6d4c534e6b50950109034d52495445564158515a5c0e33062f042b642766210c38126036206922a1,0x236a6d6621626b5e1f5a69561d5267011b4e444a19463642173e8a387e343a305f2c11285d2482205b1c0f1859140d10570c0ba2559e099a5396a10851409f8e02069d8400809b7c4f7899744d70976c4b68935c4758915445038f50434c8d4892048b07860000008732612e852a88268322371e811a35167f12330e7d0a31a07b9c2f9879942d90778c2b89753929057315277a717625726f6e1341633f6595644960,0x6c8d6e8f709172937495769978377a337c2f7e2b802782898417863f615188008a4d8c498e459041925f943b967b987d9a7f9c819e83a002a2570a590c5b125d08873915166018631a651c671e692025226b28a12a1f2c9f2e1d309d321b349b366419790000008505770713407542114473460f48714a0d4c6f4e55506d0197030b524f544b564758435a535c5e10350631042d662968236a8b0e3a14623824092621,0x6f6823646d60215c6b581f5469031d50464c1b48384419408c3a80363c32612e132a5f2684225d1e111a5b160f12590e0d0a57a00b9c559809085342a19051069f8602829d7e007a9b764f72996e4d6a9766495a935647529101454e8f4a94048d078800000089346330872c8a2885243920831c3718811435107f0c33a27d9e319a7b962f92798e2d8b773b2b057517297c737827747170256c15436541674b62955e,0x7091729374957697789b7a397c357e31802d8229848b8619884163538a028c4f8e4b904792439461963d987d9a7f9c819e83a085a2510a590c5b0e5d145f08893b1718621a651c671e69206b2227246d260b2c212ea1301f329f341d369d38661b7b000000870579071542774413467548114a734c0f4e715057016f0399520d5400564d58495a455c555e6012370633042f682b6a256c8d6e8f103c16643a28232a09,0x25666f62235e6d5a21566b521f01484e1d4a3a461b428e3c82383e346330152c612886245f20131c5d1811145b100f0c59a20d9e579a0b08554409925306a18851849f80027c9d7800749b704f6c99684d649558495493034750914c96048f078a0000008b366532892e8c2a87263b22851e391a83163712810e350a7fa0339c7d9831947b902f8d793d2d0577192b7e757a29767372276e716a174567436997604b5c,0x7495769778997a9d7c3b7e378033822f842b868d881b8a4365558c518e00904d924994459663983f9a7f9c819e83a085a2870a530c5b0e5d105f1661088b3d191a641c671e69206b226d2429266f280d2a253009322134a1361f389f3a681d7d00000089057b07174479461548774a134c754e11507301590371529b540f5602584f5a4b5c475e5760621439063504316a2d6c276e8f70917293123e18663c2c0b2e23,0x716425606f5c23586d5421034a501f4c3c481d44903e843a40366532172e632a88266122151e5f1a13165d12110e5b0a0fa0599c0d0857460b945506098a5386a182517e9f7a02769d72006e9b6a4f6699624b5695524901934e980491078c0000008d3867348b308e2c89283d2487203b1c851839148310370c81a2359e7f9a33967d92318f7b3f2f05791b2d80777c2b7875742970736c2768194769456b4d5e975a,0x78997a9b7c9f7e3d803982358431862d888f8a1d8c4567578e539002924f944b964798659a419c819e83a085a2870a890c550e5d105f12611863088d3f1b1c661e69206b226d246f262b28712a0f2c272e0d3423360938213aa13c6a1f7f0000008b057d0719467b48174a794c154e7750130175035b5273549d561158515a005c4d5e4960596264163b063704336c2f6e29709172937495769714401a683e3025320b,0x2762715e255a6f5623524c01214e3e4a1f469240863c423867341930652c8a2863241720611c15185f1413105d0c11a25b9e0f0859480d9657060b8c558809845380a17c51789f7402709d6c00689b644f6097544b0395509a0493078e0000008f3a69368d32902e8b2a3f2689223d1e871a3b168512390e830a37a0819c35987f9433917d4131057b1d2f82797e2d7a77762b72756e296a73661b496b476d995c4d58,0x7c9d7ea1803f823b84378633882f8a918c1f8e476959905592519400964d98499a679c439e83a085a2870a890c8b0e57105f126114631a65088f411d1e68206b226d246f2671282d2a732c112e29300f3227380b3a233c093e6c21810000008d057f071b487d4a194c7b4e17507901150377525d5475569f58135a535c025e4f604b625b6466183d063904356e31702b72937495769778997a9b16421c6a40340d3625,0x7360275c715825544e032350404c21489442883e443a69361b32672e8c2a65261922631e171a611615125f0e130a5da011085b4a0f9859060d8e578a0b865582097e537aa17651729f6e026a9d6600629b5e4d5297019c04950790000000913c6b388f3492308d2c41288b243f20891c3d1887143b10850c39a2839e379a819635937f4333057d1f31847b802f7c79782d7477702b6c756829641d4b6d496f4f5a9956,0x80098241843d863988358a318c938e2190496b5b925794539602984f9a4b9c699e45a085a2870a890c8b0e8d10591261146316651c670891431f206a226d246f267128732a2f2c752e13302b32113429360f3c253e0b406e23830000008f0581071d4a7f4c1b4e7d5019017b03175279545f567758a15a155c555e516000624d645d66681a3f063b04377033722d7495769778997a9b7c9d7e9f18441e6c4238273a0d,0x295e735a275650522501424e234a96448a40463c6b381d3469308e2c67281b246520191c631817146110150c5fa213085d4c119a5b060f90598c0d8857840b80557c09785374a170516c9f6802649d60005c99039e04970792000000933e6d3a913694328f2e432a8d2641228b1e3f1a89163d12870e3b0a85a0399c83983795814535057f2133867d82317e7b7a2f7679722d6e776a2b6675621f4d6f4b719b584f54,0x8443863f883b8a378c338e959023924b6d5d9459965598519a009c4d9e6ba047a2870a890c8b0e8d108f125b1463166518671e6908934521226c246f267128732a752c312e773015322d3413362b38113a29400d42702585000000910583071f4c814e1d507f011b037d5219547b566158795a095c175e5760536202644f665f686a1c41063d04397235742f769778997a9b7c9d7e9f80a1820b1a46206e443c0f3e27,0x755c2958015427034450254c98468c42483e6d3a1f366b32902e692a1d2667221b1e651a19166312170e610a15085f4e139c5d0611925b8e0f8a59860d82577e0b7a55760972536ea16a51669f62025e9d5aa00499079400000095406f3c933896349130452c8f2843248d20411c8b183f1489103d0c87a23b9e859a399783473705812335887f8433807d7c31787b742f70796c2d6877642b60214f714d7300569b52,0x88418a3d8c398e3590979225944d6f5f965b98579a539c029e4fa06da2490a890c8b0e8d108f1291145d166518671a69206b08954723246e267128732a752c772e3330793217342f3615382d3a133c2b3e114472278700000093058507214e83501f0181031d527f541b567d58635a7b5c0b5e19605962556451660068616a6c1e43063f043b7437763178997a9b7c9d7e9f80a18209840d86451c482270464029420f,0x2b5a035629524601274e4f488e444a406f3c21386d3492306b2c1f2869241d20671c1b1865141910630c17086150159e5f0613945d90118c5b880f8459800d7c57780b745570096c5368a16451609f5c02589b9a960000009742713e953a98369332472e912a45268f22431e8d1a41168b123f0e890a3da0879c3b99854939058325378a818635827f7e337a7d7631727b6e2f6a79662d62775e23007307759d54a204,0x8c3f8e3b903792999427964f7161985d9a599c559e51a000a26f0a4b0c8b0e8d108f12911493165f18671a691c6b226d08974925267028732a752c772e793035327b3419363138173a2f3c153e2d4013422b29890000009505870723508501210383521f5481561d587f5a655c7d5e0d601b625b6457665368026a636c6e20450641043d763978337a9b7c9d7e9f80a18209840b860f88478a431e4a24724844114674,0x52582b54480329509c4a90464c42713e233a6f3694326d2e212a6b261f22691e1d1a67161b12650e1908630117a0610615965f92138e5d8a11865b820f7e597a0d7657720b6e556a09665362a15e515a9f569800000099447340973c9a3895344930932c4728912445208f1c43188d1441108b0c3fa2899e3d9b874b3b058527398c838837848180357c7f7833747d70316c7b682f6479602d5c25027500770a049d07,0x903d9239949b96294c0073639a5f9c5b9e57a053a2020a710c4d0e8d108f12911493169518611a691c6b1e6d246f08994b2728722a752c772e79307b3237347d361b38333a193c313e17402f4215442d4613000000979889072501870323528554215683581f5a815c675e7f600f621d645d665968556a516c656e7022470643043f783b7a357c9d7e9f80a18209840b860d88118a498c458e41200526744a48762b8b,0x2d564a522b019e4c92484e447340253c713896346f30232c6d2821246b201f1c69181d1467101b08650319a263061798619415905f8c13885d8411805b7c0f7859740d70576c0b6855640960535ca1580c0000009b467542993e9c3a97364b32952e492a93264722911e451a8f1643128d0e410a8ba03f00894d3d0587293b8e858a39868382377e817a35767f72336e7d6a31667b622f5e545a27047702799f079a9d,0x9c039e537969a065a2610a5d0c590e55107712021493169518971a991c9b1e67206f227124732a75089f002d2e78307b327d347f3681383d3a833c213e39401f4237441d4635481b4a334c194e7c31910000002b548d5629588b5a275c895e256087626d6485661568236a636c5f6e5b7057726b7476284d064904457e41803b8209840b860d880f8a118c138e17904f924b94479643983f9aa126012c7a072f9d058f,0xa01984e034a79462b42773e9c3a75362932732e272a712625226f1e231a6d1621086b561f0e69061d9e679a1b966592198e638a17866182157e5f7a13765d72116e5b6a0f6659620d5e12040b07a00000009f44a2409d3c00389b344f30992c4d2897244b20951c491893144710910c45098f0243058d2f41948b903f8c89883d8487803b7c857839748370376c816835645a60335c505831542d577d557fa14c7b48,0xa0557b6ba2670a630c5f0e5b105712791451169518971a991c9b1e9d20692271247326752c7774a1022f307a327d347f368138833a3f3c853e23403b42214439461f48374a1d4c354e1b507e33930000009f568f582b5a8d5c295e8b60276289646f668768176a256c656e61705d72597c6d76782a4f064b04478043823d840b860d880f8a118c138e1590199200944d964998459a419c099e3128032e08010591072d,0x9a50524c7b482d4479409e3c77382b347530292c732827247120251c6f1823086d5821106b061fa0699c1d9867941b90658c198863841780617c15785f7413705d6c11685b640f6014040d07a2000000094e0a429f3e023a9d3600329b2e4f2a99264d22971e4b1a95164912930e470b915145058f3143968d92418e8b8a3f8689823d7e877a3b768572396e836a37665c62355e015a33560c032f597f57817d4aa146,0x96d0a690c650e61105d1259147b165318971a991c9b1e9d209f226b2473267528772e7908035131327c347f368138833a853c413e874025423d4423463b48214a394c1f4e37501d01803595000000a105935a2d5c8f5e2b608d6229648b667168896a196c276e677063725f745b766f787a2c00064d04498245843f860d880f8a118c138e159017921b9402964f984b9a479c439e0ba033a2572a52307e7d072f5891,0x544e7d4a2f467b42a03e793a2d3677322b2e752a29267322271e711a25086f5a23126d0621a26b9e1f9a69961d92678e1b8a65861982637e177a617615725f6e136a5d66116216040f070a0000000b507f4ca140513c9f3802349d30002c9b284f2499204d1c97184b149510490d93534705913345988f9443908d8c41888b843f80897c3d7887743b70856c39685e643760035c35580e529c01315b81598309480c44,0xc6b0e671063125f145b167d18551a991c9b1e9d209f22a1246d267528772a79307b080b5333347e368138833a853c873e4340894227443f4625483d4a234c3b4e215039011f0382379700000009059507315e91602d628f642b668d68736a8b6c1b6e29706972657461765d78717a7c2e02064f044b84478641880f8a118c138e1590179219941d965198009a4d9c499e45a00da2350a597f6f2c543280525a935c2f,0x7f4c31487d44a2407b3c2f3879342d30772c2b2875242920731c2708715c25146f06230a6da0219c6b981f9469901d8c67881b846580197c637817746170156c5f681364180411070c0000000d01814e0b4a533ea13a51369f32022e9d2a00269b224f1e991a4d1697124b0f955549059335479a919645928f8e438a8d8641828b7e3f7a89763d72876e3b6a60663962525e375a10549e035650335d835b850e460942,0x106912651461165d187f1a571c9b1e9d209f22a12409266f28772a792c7b327d080d5535368038833a853c873e894045428b4429464148274a3f4c254e3d5023013b0321528439990000000b059707335c95622f6491662d688f6a756c8d6e1d702b726b74677663785f7a737c7e30510600044d864988438a118c138e1590179219941b961f98539a029c4f9e4ba047a20f0a370c5b81710e6d2e563482545e316093,0x334a7f460a427d3e313a7b362f32792e2d2a77262b22751e2908735e27167106250c6fa2239e6d9a21966b921f8e698a1d8667821b7e657a19766372176e616a15661a0413070e0000000f0383500d4c1048093c5338a13451309f2c02289d2400209b1c4f1899144d1197574b059537499c939847949190458c8f8843848d80417c8b783f7489703d6c62683b645460395c1256a0525801814e355f855d870b445540,0x14671663185f1a811c591e9d209f22a12409260b28712a792c7b2e7d347f080f573738823a853c873e89408b4247448d462b48434a294c414e27503f0125033d522354863b9b0000000d059907355e9760336693682f6a916c776e8f701f722d746d766978657a617c757e8032530602044f884b8a458c138e1590179219941b961d98219a559c519e00a04da2490a110c390e5d8373106f126b305836845662956431,0x81480c447f40333c7d3831347b302f2c79282d2477202b08756029187306270e710a25a06f9c23986d9421906b8c1f8869841d80677c1b7865741970636c17681c04150710000000115285010f4e124a0d46553a09365332a12e512a9f2602229d1e001a9b164f1399594d0597394b9e959a49969392478e918a45868f82437e8d7a41768b723f6e646a3d6656623b5e1458a2545a038350354c3761875f8957420b3e,0x18651a611c831e5b209f22a12409260b280d2a732c7b2e7d307f3681081159393a843c873e89408b428d4449468f482d4a454c2b4e43502901410327523f542556883d9d0000000f059b07376099623564976a316c936e7970917221742f766f786b7a677c637e7780823455065104008a4d8c478e1590179219941b961d981f9a239c579e53a002a24f0a4b0c130e3b105f85751271146d1669325a38865866336895,0xe468142353e7f3a33367d32312e7b2a2f2679222d0877622b1a75062910730c27a2719e259a6f9623926d8e218a6b861f82697e1d7a67761b72656e196a1e04170712000000135487031150144c0f4859440b3855340930532ca12851249f20021c9d1800159b5b4f05993b4da0979c4b9895944990938c4788918445808f7c43788d744170666c3f6858643d60165a0a565c528501374e834a396389618b0d40573c,0x1c631e85205d22a12409260b280d2a0f2c752e7d307f3281388308135b3b3c863e89408b428d448f464b48914a2f4c474e2d5045012b0343522954415627588a3f9f00000011059d0739629b6437669968356e95707b72937423763178717a6d7c697e65807982843657065304028c4f8e4990179219941b961d981f9a219c259e59a055a2510a000c4d0e15103d126187771473166f186b1a67345c3a885a6a976c33,0x83443740813c35387f3433307d2c31287b242f0879642d1c77062b12750e290a73a0279c719825946f90238c6d8821846b801f7c69781d7467701b6c2004190714000000155689521301164e114a5b460f4257360b32552e092a5326a122511e9f1a02179d5d00059b3d4fa2999e4d9a97964b92958e498a93864782917e457a8f764372686e416a5a663f62185c0c585e5487033950854c10483b658b638d593e0d3a,0x2087225f2409260b280d2a0f2c112e77307f328134833a8508155d3d3e88408b428d448f4691484d4a934c314e49502f0147032d5245542b564358295a8c41a100000013059f073b649d6639689b6a376c99727d7495762578337a737c6f7e6b8067827b84863859065504518e00904b9219941b961d981f9a219c239e27a05ba2570a530c020e4f1017123f14638979167518711a6d1c691e65365e3c8a5c6e357097,0x3942833e373a813635327f2e332a7d2631087b662f1e79062d1477102b0c75a2299e739a27967192258e6f8a23866d82217e6b7a1f7669721d6e22041b071600000017588b5415031850134c5d4811445b400d3457300b2c552809245320a11c51199f5f02059d3f000a9ba04f9c99984d9497904b8c958849849380477c917845746a70436c5c6841641a5e0e5a605689523b01874e124a85463d678d658f0f3c5938,0x2461260b280d2a0f2c112e1330793281348336853c8708175f3f408a428d448f469148934a4f4c954e33504b01310349522f5447562d58455a2b5c8e43090000001505a1073d669f683b6a9d6c396e9b7037769778277a357c757e71806d8269847d86883a5b065704539002924d941b961d981f9a219c239e25a029a25d0a590c550e5110001219144116658b7b18771a731c6f1e6b2067228938603e8c5e7299747f,0x8540393c833837348130352c7f2833087d6831207b062f1679122d0e770a2ba0759c299873942790718c25886f8423806d7c21786b741f7024041d0718000000195a8d5617521a01154e5f4a13465d42113e59320d2e572a0b265522091e531ba16151059f41020c9da2009e9b9a4f9699924d8e978a4b869582497e937a47766c72456e5e6a43661c60105c62588b543d038950144c87483b443f698f67915b3a0f36,0x280d2a0f2c112e133015327b3483368538873e8908196141428c448f469148934a954c004e975035014d0333524b54315649582f5a475c2d5e90450b000000170509073f68a16a3d6c9f6e3b709d7239749b7a297c377e778073826f846b867f888a3c5d065904559251944f961d981f9a219c239e25a027a22b0a5f0c5b0e5710531202141b164318678d7d1a791c751e71206d2269248b26633a62408e6076817899,0x3b3e853a39368332372e812a35087f6a33227d0631187b142f10790c2da2779e2b9a75962992738e278a718625826f7e237a6d76217226041f071a0000001b5c8f5819541c031750614c15485f4413405d3c0f30592c0d2857240b20551d09635305a143510e9f0a02a09d9c00989b944f90998c4d8897844b80957c49786e744770606c45681e62125e645a8d563f528b01164e894a3d468742416b91699311385b34,0x2c112e1330153217347d368538873a89408b081b6343448e469148934a954c974e0250990137034f5235544d5633584b5a315c495e2f6092470d00000019050b07416a096c3f6ea1703d729f743b769d78837e39807982758471866d88818a8c3e5f065b045794539600981f9a219c239e25a027a2290a2d0c610e5d105912551451161d18451a698f7f1c7b1e772073226f246b268d28652a0f3c644290627a9b7c2b,0x873c3b3885343930832c3708816c35247f06331a7d1631127b0e2f0a79a02d9c77982b947590298c738827847180257c6f782374280421071c0000001d5e915a1b561e521901634e174a614615425f3e133a5b2e0f2a59260d22571f0b65550509455310a10c51a29f9e029a9d9600929b8e4f8a99864d82977e4b7a70764972626e476a20641460665c8f5841548d0318508b4c3f4889443d40436d936b955d361132,0x301532173419367f38873a893c8b428d081d6545469048934a954c974e995051019b033952005437564f58355a4d5c335e4b60316294490f0000001b050d07436c0b6e417009723f74a1763d789f7a857c9d827b84778673886f8a838c8e4061065d0459965598029a219c239e25a027a2290a2b0c2f0e63105f125b14571653181f1a471c6b91811e7d207922752471266d288f2a672c112e133e664492647e2d803b,0x3d3a87363b32852e3908836e37268106351c7f1833147d10310c7ba22f9e799a2d9677922b8e758a29867382277e717a25762a0423071e0000001f60935c1d5820541b036550194c634817446140153c5f38112c5b280f2459210d6757050b475512090e530aa1a0519c9f9802949d90008c9b884f8499804d7c72784b746470496c22661662685e915a43568f521a018d4e414a8b463f42893e456f956d9713345d30,0x3419361b38813a893c8b3e8d448f081f674748924a954c974e99509b0153039d523b5402563958005a375c4f5e35604d623364964b110000001d050f07456e0d7043720b74417609783f7aa17c877e9f802f867988758a718c858e904263065f045b98579a519c239e25a027a2290a2b0c2d0e3110651261145d165918551a211c491e6d9383207f227b24772673286f2a912c692e13301532174068469466823d847d,0x89383d3487303b08857039288306371e811a35167f12330e7d0a31a07b9c2f9879942d90778c2b8875842980737c27782c042507200000002162955e1f5a22561d5267011b4e654a19466342173e613a15365d2a11265b230f6959050d4957140b10550c09a2539ea19a51969f92028e9d8a00869b824f7e747a4d7666724b6e246818646a60935c455891541c038f50434c8d4841448b403f3c4771976f995f32132e,0x381d3a833c8b3e8d408f4691082169494a944c974e99509b019d0355529f543d5651583b5a025c395e006037624f643566984d130000001f05110747700f7245740d7643780b7a417c097e8980a18231843f8a778c738e87909244650661045d9a599c539e25a027a2290a2b0c2d0e2f103312671463165f185b1a571c231e4b206f95852281247d267928752a712c932e6b301532173419361b426a489668867f887b,0x3f3689323d0887723b2a85063920831c3718811435107f0c33a27d9e319a7b962f92798e2d8a77862b82757e297a2e0427072200000023649760215c24581f5469031d50674c1b4865441940633c1738613413285d25116b5b050f4b59160d12570e0b0a55a0099c5398a19451909f8c02889d840080767c4f7868744d70266a1a666c62955e475a93561e529101454e8f4a43468d42413e8b3a497399719b15305f2c,0x3c853e8d408f4291489308236b4b4c964e99509b019d039f525754a1563f58535a3d5c515e3b6002623964006637689a4f15000000210513074972117447760f78457a0d7c437e0b808b82098433864188818e759089929446670663045f9c5b9e55a027a2290a2b0c2d0e2f103112351469166518611a5d1c591e25204d227197872483267f287b2a772c732e95306d32173419361b381d3a1f446c4a986a8a7d8c79,0x8b343f0889743d2c87063b22851e391a83163712810e350a7fa0339c7d9831947b902f8c79882d8477802b7c300429072400000025669962235e265a21566b521f01694e1d4a67461b42653e193a633617325f27136d5d05114d5b180f1459100d0c57a20b9e559a09965392a18e518a9f860282787e007a6a764f72286c1c686e649760495c9558205493034750914c45488f4443408d3c41384b759b739d612e152a,0x408f429144934a9508256d4d4e98509b019d039f52a15459560958415a555c3f5e53603d6251643b660268396a9c0017000000230515074b7413764978117a477c0f7e45800d828d840b863588438a838c7f928b94964869066504619e5da057a2290a2b0c2d0e2f103112331437166b18671a631c5f1e5b2027224f24739989268528812a7d2c792e753097326f3419361b381d3a1f3c213e87466e4c9a6c8e7b9077,0x41088b763f2e89063d2487203b1c851839148310370c81a2359e7f9a33967d92318e7b8a2f8679822d7e32042b072600000027689b642560285c23586d5421036b501f4c69481d4467401b3c653819346330156f5f05134f5d1a11165b120f0e590a0da0579c0b9855940990538ca18851847a80027c6c7800742a6e1e6a706699624b5e975a225695524901934e474a914645428f3e433a8d364d779d759f172c6129,0x449346954c9708276f4f509a019d039f52a15409565b580b5a435c575e416055623f6453663d68516a3b6c9e0219000000250517074d7615784b7a137c497e118047820f848f860d88378a458c858e81907d96984a6b06670463a05fa2590a2b0c2d0e2f1031123314351639186d1a691c651e61205d2229240026759b8b28872a832c7f2e7b307732993471361b381d3a1f3c213e234089429148704e9c6e9279948d,0x8d7841308b063f2689223d1e871a3b168512390e830a37a0819c35987f9433907d8c31887b842f8034042d0728000000296a9d6627622a5e255a6f5623526d01214e6b4a1f4669421d3e673a1b36657c192e610515005f1c13185d1411105b0c0fa2599e0d9a57960b92558e098a53860882517e6e7a02762c70206c72689b644d60995c245897544b039550494c934847449140453c8f3843324f799f77a1632b1771,0x48974e9908297100019c039f52a15409560b585d5a0d5c455e596043625764416655683f6a536c3d6ea0511b000000270519074f78177a4d7c157e4b8013824984118691880f8a398c478e879083927f947b4c6d06690465a2610a5b0c2d0e2f1031123314351637183b1a6f1c6b1e672063225f242b260228779d8d2a892c852e81307d3279349b3673381d3a1f3c213e234025428b449346954a72509e70968f989a,0x43328d0641288b243f20891c3d1887143b10850c39a2839e379a819635927f8e338a7d86318236042f072a0000002b6c9f6829642c60275c715825546f0323506d4c21486b441f40693c1d3867341b30652d1702611e151a5f1613125d0e110a5ba00f9c59980d9457900b8c55887e845380707c51782e72226e746a9d664f629b5e265a99564d5297014b4e954a49469342473e913a45088f7a007ba1790919736305,0x509b082b7302039e52a15409560b580d5a5f5c0f5e47605b62456459664368576a416c556e3f70a2531d00000029051b07007a197c4f7e17804d8215844b861388938a118c3b8e49908992859481967d9891066b04670a630c5d0e2f103112331435163718391a3d1c711e6d206922652461262d28512a799f8f2c8b2e873083327f347b369d38753a1f3c213e2340254227448d469548974a994c7401a0729a9c4e6f,0x8f06432a8d2641228b1e3f1a89163d12870e3b0a85a0399c839837948190358c7f883384380431072c0000002d6ea16a2b662e62295e735a2756715225016f4e234a6d4621426b3e1f3a69361d32672f1b756320171c611815145f10130c5da2119e5b9a0f9659920d8e578a80865582727e537a30742470766c9f6800649d60285c9b584f5499034d50974c4b4895444940933c4708917c4534027d097b0b65051951,0x82d755152a05409560b580d5a0f5c615e116049625d6447665b68456a596c436e577041720a551f0000002b051d07027c1b7e008019824f8417864d88158a958c138e3d904b928b94879683987f9a939c9e04690c650e5f103112331435163718391a3b1c3f1e73206f226b24672663282f2a532c7ba1912e8d308932853481367d389f3a773c213e23402542274429468f48974a994c9b019d4e7603a2745071066d,0x452c8f2843248d20411c8b183f1489103d0c87a23b9e859a39968392378e818a35863a0433072e0000002f70096c2d6830642b60755c2958735427037150254c6f4823446d40213c6b381f3469311d776705191e631a17166112150e5f0a13a05d9c11985b940f90598c828857847480557c32762672786ea16a02669f622a5e9d5a00569b524f01994e4d4a97464b42953e4908937e47369106517f0b7d0d1b536522,0x775354a2560b580d5a0f5c115e636013624b645f6649685d6a476c5b6e4570597243740c57210000002d051f07517e1d8002821b84008619884f8a178c978e15903f924d948d968998859a819c959ea001730e67106112331435163718391a3b1c3d1e4120752271246d266928652a312c552e7d0993308f328b34873683387f3aa13c793e23402542274429462b48914a994c9b4e9d039f082f5078520a76066f046b,0x912a45268f22431e8d1a41168b123f0e890a3da0879c3b9885943990838c37883c0435073000000031720b6e2f6a53662d62775e2b5a755629527301274e714a25466f42233e6d3a21366b331f7969321d55651c191863141710610c15a25f9e139a5d9611925b8e848a59867682577e347828747a70096c5168a1642c609f5c02589d5400039b504f4c99484d4497404b08958049389306472e05810d7f0f67241b20,0x560a580d5a0f5c115e1360656215644d6661684b6a5f6c496e5d7047725b7445760e59230000002f05210753801f8251841d8602881b8a008c198e9990179241944f968f988b9a879c839e97a0040375067112631435163718391a3b1c3d1e3f204322772473266f286b2a672c332e57307f0b953291348d368938853a813c093e7b402542274429462b482d4a934c9b4e9d509f52a1083179a2017a540c78556d1069,0x4728912445208f1c43188d1441108b0c3fa2899e3d9a87963b92858e398a3e0437073200000033740d70316c34682f6479602d5c77582b5475032950734c2748714425406f3c23386d35217b6b051f5769261b1a65161912630e170a61a0159c5f9813945d90868c5b8878845980367a2a767c720b6e536a09662e62a15e515a9f5602529d01004e9b4a4f4699424d0897824b3a95064930932c55830f81111d22671e,0x5a0f5c115e13601562676417664f68636a4d6c616e4b705f7249745d764778105b25000000310523075582218453861f88518a1d8c028e1b909b92199443960098919a8d9c899e85a099a20a52770673046f163718391a3b1c3d1e3f204122452479267528712a6d2c692e35305932810d973493368f388b3a873c833e0b407d42274429462b482d4a2f4c954e9d509f01a1540908337b57580c037c560e7a126b1465,0x93264722911e451a8f1643128d0e410a8ba03f9c89983d9487903b8c400439073400000035760f72336e366a31667b622f5e795a2d5677522b01754e294a73462742713e253a6f37237d6d0521596b281f2467181b146510190c63a2179e619a15965f92888e5d8a7a865b82387c2c787e740d70556c0b6830640960535ca15851549f0302509d4c00489b444f0899844d3c97064b32952e492a578511831369201d1c,0x5e13601562176469661968006a656c4f6e63704d7261744b765f78497a125d2700000033052507578423865588218a538c1f8e51901d929d941b964598029a939c8f9e8ba087a29b0a0c547906750471146d1a3b1c3d1e3f204122432447267b28772a732c6f2e6b3037325b34830f99369538913a8d3c893e85400d427f4429462b482d4a2f4c314e97509f01a10309560b08357d595a0e5c11527e58107c16671839,0x49249320471c911845148f10430c8da2419e8b9a3f9689923d8e42043b0736000000377811743570386c33687d6431607b5c2f5879542d0377502b4c754829447340273c7139257f6f05235b6d2a21266b221d1667121b0e650a19a0639c179861948a905f8c7c885d843a7e2e7a80760f72576e0d6a32660b62555e095a5356a15251019f4e024a9d4600089b864f3e99064d3497304b2c952859871385151f1e691a,0x62176419666b681b6a026c676e007065724f7463764d78617a4b7c145f290000003505270759862588578a238c558e219053921f949f961d98479a519c959e91a08da2890a9d0c0e567b06770473166f18691e3f2041224324452649287d2a792c752e71306d3239345d3685119b38973a933c8f3e8b4087420f4481462b482d4a2f4c314e33509901a10309520b580d08377f5b5c105e13601554805a127e1a3b1c3d,0x9522491e931a47169112450e8f0a43a08d9c41988b943f9044043d0738000000397a137637723a6e356a7f6633627d5e315a7b562f5279012d4e774a2b467542293e733b27817105255d6f2c23286d24212069141d10670c1ba2659e199a63968c92618e7e8a5f863c80307c8278117459700f6c34680d6457600b5c555809545303a150514c9f4802089d8800409b064f3699324d2e972a4b265b891587176b1c1f18,0x661b686d6a1d6c516e697002726774007665784f7a637c4d7e16612b000000370529075b88278a598c258e5790239255942196a1981f9a499c539e97a093a28f0a8b0c9f0e10587d0679047518711a6b1c3d224324452647284b2a7f2c7b2e773073326f343b365f3887139d3a993c953e91408d428944114683482d4a2f4c314e335035019b0309520b540d5a0f0839815d5e1260156217641956825c14801e3f2041,0x4b20951c491893144710910c45a28f9e439a8d96419246043f073a0000003b7c157839743c70376c816835647f60335c7d5831547b032f50794c2d4877442b40753d29837305275f712e252a6f2623226d1e1f12690e1d0a67a01b9c65988e946390808c61883e82327e847a13765b72116e366a0f6659620d5e575a0b5655520901534ea14a51089f8a02429d0600389b344f30992c4d2897245d8b178919211a6b16,0x6a6f6c1f6e53706b72517469760278677a007c657e4f8018632d00000039052b075d8a298c5b8e27905992259457962398099a219c4b9e55a099a2950a910c8d0ea110125a7f067b04771a731c6d1e3f2041264728492a4d2c812e7d307932753471363d38613a89159f3c9b3e974093428f448b461348854a2f4c314e3350350137039d520b540d560f5c11083b835f601462176419661b681d58845e168222432445,0x971e4b1a95164912930e470a91a0459c8f984394480441073c0000003d7e177a3b763e72396e836a37668162355e7f5a33567d5231017b4e2f4a79462d42773f2b85750529617330272c712825246f20231c6b101f0c69a21d9e679a90966592828e638a40843480867c15785d741370386c11685b640f60595c0d5857540b035550094c5308a18c51449f06023a9d3600329b2e4f2a99264d225f8d198b1b6d182114,0x6e217055726d7453766b78517a697c027e678000821a652f0000003b052d075f8c2b8e5d9029925b9427965998259a0b9c239e4da057a29b0a970c930e8f100912145c81067d04791c751e6f2041224324452a4b2c4f2e83307f327b34773673383f3a633c8b17a13e9d409942954491468d48154a874c314e33503501370339529f540d560f58115e13083d856162166419661b681d6a1f6c715a8660188426472849,0x4d1c97184b149510490c93a2479e919a45964a0443073e0000003f80197c3d7840743b70856c396883643760815c35587f5433037d50314c7b482f4479412d8777052b637532292e732a27267122251e6f1a210e6b0a1fa0699c929867948490658c42863682887e177a5f7615723a6e136a5d6611625b5e0f5a59560d5257010b4e5508098e5346a106513c9f3802349d30002c9b284f249920618f1b8d1d23166d12,0x7257746f7655786d7a537c6b7e5180698202841c67310000003d052f07618e2d905f922b945d9629985b9a279c0d9e25a04fa2590a9d0c990e951091120b14165e83067f047b1e77207122432445264728492e0030853281347d367938753a413c653e8d1909409f429b44974693488f4a174c894e33503501370339523b54a1560f58115a136015083f87636418661b681d6a1f6c216e7370235c88621a862a4b2c4d,0x991a4d1697124b0e950a49a0939c47984c0445074000000041821b7e3f7a42763d72876e3b6a85663962835e375a815635527f01334e7d4a31467b432f8979052d6577342b30752c292873242720711c25186d0c21a26b9e949a69968692678e448838848a80197c617817743c70156c5f6813645d60115c5b580f5459030d5057080b9055480906533ea13a51369f32022e9d2a00269b224f1e63911d8f1f6f142310,0x767178577a6f7c557e6d8053826b8451861e69330000003f05310763902f9261942d965f982b9a5d9c299e0fa027a2000a5b0c9f0e9b10971293140d161860850681047d207922732445264728492a4b2c4d32873483367f387b3a773c433e67408f1b0b42a1449d469948954a914c194e8b503501370339523b543d560958115a135c15621708418965661a681d6a1f6c216e237075722574595e8a641c882e4f3002,0x4f1899144d10970c4ba2959e499a4e0447074200000043841d80417c44783f7489703d6c87683b648560395c83583754810335507f4c33487d45318b7b052f6779362d32772e2b2a75262922731e271a7116230a6da0969c6b9888946990468a3a868c821b7e637a19763e72176e616a15665f62135e5d5a11565b520f0159080d92574a0b065540093c5338a13451309f2c02289d2400209b1c65931f912125126f0e,0x7a597c717e57806f8255846d865388206b35000000410533076592319463962f98619a2d9c5f9e2ba011a2290a020c5d0ea1109d12991495160f181a62870683047f227b2475264728492a4b2c4d2e4f3000368538813a7d3c793e45406942911d0d4409469f489b4a974c934e1b508d01370339523b543d563f580b5a135c155e17641908438b67681c6a1f6c216e23702572777427765b7873608c661e8a32513489,0x9b164f12990e4d0a97a04b9c500449074400000045861f82437e467a41768b723f6e896a3d6687623b5e855a395683523701814e354a7f47338d7d0531697b382f3479302d2c77282b247520291c731827146fa2989e6d9a8a966b92488c3c888e841d80657c1b7840741970636c1768616415605f5c13585d5411035b080f94594c0d0657420b3e553a09365332a12e512a9f2602229d1e001a67952193237110250c,0x7e73805982718457866f88558a226d3700000043053507679433966598319a639c2f9e61a02da2130a2b0c510e5f1009129f149b169718111a1c648906850481247d267728492a4b2c4d2e4f3000320234533a833c7f3e7b4047426b44931f0f460b48a14a9d4c994e95501d018f0339523b543d563f58415a0d5c155e176019661b08458d696a1e6c216e237025722774797629785d7a757c5b628e68208c368b3887,0x149b104f0c99a24d9e01044b0746000000478821844580487c43788d7441708b6c3f6889643d60875c3b58855439038350374c8149358f7f05336b7d3a31367b322f2e792a2d2677222b1e751a291673129aa06f9c8c986d944a8e3e8a90861f82677e1d7a42761b72656e196a63661762615e155a5f5613525d0811965b4e0f0659440d40573c0b3855340930532ca12851249f20021c9d186997239525270e710a,0x825b8473865988718a578c246f390000004505370769963598679a339c659e31a063a22f0a150c2d0e531061120b14a1169d18991a131c1e668b06870483267f28792a4b2c4d2e4f3000320234513655388d3e81407d4249446d46952111480d4a094c9f4e9b5097011f0391523b543d563f58415a435c0f5e176019621b681d08478f6b6c206e23702572277429767b782b7a5f7c777e5d807564906a228e3a893c85,0x9d12000e9b0a4fa003044d0748000000498a238647824a7e457a8f7643728d6e416a8b663f62895e3d5a87563b528501394e834b37918105356d7f3c33387d3431307b2c2f2879242d20771c2b1875142910719e8e9a6f964c90408c9288218469801f7c44781d7467701b6c656819646360175c615815545f0813985d5011065b460f42593e0d3a57360b32552e092a5326a122511e9f1a02166b99259727730c9ca2,0x8675885b8a738c598e26713b000000470539076b98379a699c359e67a033a2650a310c170e2f10551263140d1609189f1a9b1c151e20688d0689048528812a7b2c4d2e4f300032023451365338573a8f3c8b427f444b466f489723134a0f4c0b4ea1509d019903215293543d563f58415a435c455e116019621b641d6a1f0849916d6e22702572277429762b787d7a2d7c617e79805f8277845d66926c24903e874083,0x2109d0c00a252044f074a0000004b8c258849844c80477c917845748f70436c8d6841648b603f5c89583d5487033b50854d39938305376f813e353a7f3633327d2e312a7b262f22791e2d1a77162b12750e909c71984e92428e948a23866b82217e467a1f7669721d6e676a1b666562195e635a17566108159a5f0113065d4811445b400f3c59380d3457300b2c552809245320a11c51189f146d9b2799299e0a73a0,0x8a5d8c758e5b9028733d00000049053b076d9a399c6b9e37a069a2350a670c330e19103112571465160f180b1aa11c9d1e1720226a8f068b04872a832c7d2e4f300032023451365338553a593c913e8d4089464d48714a9925154c114e0d5009019f039b52235495563f58415a435c455e476013621b641d661f6c21084b936f702472277429762b782d7a7f7c2f7e63807b82618479865f887768946e269242854481,0x9f0e020a542b0007040000004d8e278a4b864e82497e937a47769172456e8f6a43668d62415e8b5a3f5689523d01874f3b95850539718340373c813835347f30332c7d2831247b202f1c79182d147710a00c734c50944490968c25886d842380487c21786b741f70696c1d6867641b60655c1958639a179c610315065f4a13465d42113e5b3a0f3659320d2e572a0b265522091e531aa11651126f9d299b0875a2929e,0x8e77905d922a753f0000004b053d076f9c3b9e6da039a26b0a370c690e35101b12331459166718111a0d1c091e9f201922246c91068d04892c852e7f300032023451365338553a573c5b3e93408f428b44874a734c9b27174e13500f010b03a1529d5425569758415a435c455e4760496215641d661f68216e23084d957172267429762b782d7a2f7c817e318065827d8463867b88618a798c5f6a967028944683484f,0x510c560402074e0000002d90298c4d8850844b80957c497893744770916c45688f6443608d5c41588b543f0389003d9787053b738542393e833a37368132352e7f2a33267d22311e7b1a2f167912a20e770a019646924f8e278a6f8625824a7e237a6d7621726b6e1f6a69661d62675e1b5a6508199e63521706614c15485f4413405d3c11385b340f30592c0d2857240b20551c09185314a110719f2b9d9894a0759c,0x925f942c77410000004d053f07719e3da06fa23b0a6d0c390e6b1037121d1435165b18691a131c0f1e0b20a1221b24266e93068f048b2e87308132023451365338553a573c593e5d40954291448d468948854e9d291950150111030d5209549f562758995a435c455e476049624b6417661f68216a237025084f97737428762b782d7a2f7c317e8380338267847f8665887d8a638c7b8e6190796c98722a964a004c75,0x582f51075000000000922b8e4f8a01864d82977e4b7a95764972936e476a916645628f5e435a8d5641528b023f9989053d7587443b40853c393883343730812c35287f2433207d1c31187b140a10790c96a248949a90298c718827844c80257c6f7823746d70216c6b681f6469601d5c67081ba065541906634e174a614615425f3e133a5d3611325b2e0f2a59260d22571e0b1a55160912530e73a1049f2d779e0398,0x962e79430000004f05410773a03fa2710a3d0c6f0e3b106d1239141f1637185d1a6b1c151e11200d2209241d262870950691048d308932833451365338553a573c593e5b405f42974493468f488b4a874c02001b01170313520f540b56a158295a9b5c455e476049624b644d661968216a236c25722708989975762a782d7a2f7c317e33808582358469868188678a7f8c658e7d9063927b94616e9a742c2b4e77509f,0x53070100000002942d90008c03884f8499804d7c97784b749570496c936847649160455c8f5843548d51419b8b053f7789463d42873e3b3a85363932832e372a812635227f1e331a7d160c127b0e980a79a09c922b8e738a29864e82277e717a25766f72236e6d6a21666b621f5e69081da267561b066550194c634817446140153c5f3813345d30112c5b280f2459200d1c57180b1455105a0475092fa131529a4a96,0x7b450000000005430775a2410a730c3f0e71103d126f143b162118391a5f1c6d1e172013220f240b261f282a72970693048f328b3485365338553a573c593e5b405d42614499469548914a8d4c894e515079031952155411560d58095a2b5c9d5e476049624b644d664f681b6a236c256e27742908029b77782c7a2f7c317e33803582878437866b88838a698c818e67907f9265947d96639830709c762e9a01a12d1d,0x300000051962f92028e528a00869b824f7e997a4d7697724b6e956a49669362475e915a45568f53439d8d0541798b483f4489403d3c87383b348530392c832837248120351c7f180e147d109a0c7ba2549c2d90758c2b8850842980737c2778717425706f6c23686d6421606b081f0a69581d0667011b4e654a19466342173e613a15365f32132e5d2a11265b220f1e591a0d1657125c045507770b3109334c989e94,0x2054507770a430c750e411073123f1471163d18231a3b1c611e6f201922152411260d28212a2c749906950491348d368738553a573c593e5b405d425f4463469b48974a934c8f4e8b5053017b030954175613580f5a0b5c2d5e9f6049624b644d664f68006a1d6c256e277029762b089c9d797a2e7c317e338035823784898639886d8a858c6b8e83906992819467967f98659a327d47729e78302f511f521b,0x539831945190548c02889d8400809b7c4f7899744d70976c4b6895644960935c47589109459f8f05437b8d4a41468b423f3e893a3d3687323b2e852a39268322371e811a10167f129c0e7d0a569e4e9a778e2d8a01862b82757e297a73762772716e256a6f6623626d08210c6b5a1f0669031d50674c1b4865441940633c1738613415305f2c13285d2411205b1c0f1859145e0457075255790d330b35a0962f92] (by decide +kernel)

end CycNineteen

theorem CycNineteen.triB (n : ℕ) (hn : 31 ≤ n) (h : n % 24 = 19) :
    ∃ τ : Fin n → Equiv.Perm (Fin n), TriRot (fun i j => i ≠ j ∧ i.val + 1 ≠ j.val ∧ j.val + 1 ≠ i.val) τ := by
  obtain ⟨q, rfl⟩ : ∃ q, n = 24*q+14+5 := ⟨(n-19)/24, by omega⟩
  rcases (show q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 ∨ q = 6 ∨ 7 ≤ q by omega) with e | e | e | e | e | e | e
  · subst e; exact CycNineteen.tri_43
  · subst e; exact CycNineteen.tri_67
  · subst e; exact CycNineteen.tri_91
  · subst e; exact CycNineteen.tri_115
  · subst e; exact CycNineteen.tri_139
  · subst e; exact CycNineteen.tri_163
  · exact CycNineteen.B.result q e

/-- The step for the orders n % 24 = 19. -/
theorem OMA.solution : OMA.R_oeis_a394083_R1_H3_R1_H1_R1.H2 := by
  intro n hn h
  obtain ⟨τ, hτ⟩ := CycNineteen.triB n hn h
  obtain ⟨r, hr, hf⟩ := CycNineteenBridge.cycle_of_tri (n := n) (by omega) τ hτ.cyc hτ.supp hτ.tri
  exact ⟨r, hr, by omega⟩
