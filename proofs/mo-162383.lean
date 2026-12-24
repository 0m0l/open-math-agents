import OMAStatements.S_mo_162383
import Mathlib

-- Problem: mo-162383
-- Upstream: https://mathoverflow.net/questions/162383
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_162383
open OMA.S_mo_162383

lemma negMap {A B : Type} [AddCommGroup A] [AddCommGroup B] (f : AbHom A B) (a : A) :
    f.toFun (-a) = -f.toFun a := by
  apply eq_neg_of_add_eq_zero_left
  rw [← f.map_add, neg_add_cancel, f.map_zero]

lemma closed {G A : Type} [Group G] [AddCommGroup A] (β : G → G → A) :
    IsThreeCocycle (d2 β) := by
  intro w x y z
  simp only [d3, d2, mul_assoc]
  abel

lemma decomp {m : ℕ} (hm : 0 < m) (x y : Fin m) :
    ((addMod m hm x y).val : ℤ) + m * carryBit m x y = x.val + (y.val : ℤ) := by
  unfold addMod carryBit
  exact_mod_cast Nat.mod_add_div (x.val + y.val) m

lemma cyclic (m : ℕ) (hm : 0 < m) (w x y z : Fin m) :
    d3Cyc m hm (cyclicCocycle m) w x y z % (m : ℤ) = 0 := by
  have assoc : addMod m hm (addMod m hm x y) z = addMod m hm x (addMod m hm y z) := by
    apply Fin.ext
    simp [addMod, Nat.add_mod_mod, Nat.mod_add_mod, Nat.add_assoc]
  have h := decomp hm (addMod m hm x y) z
  rw [assoc] at h
  have hc : carryBit m (addMod m hm x y) z + carryBit m x y =
      carryBit m x (addMod m hm y z) + carryBit m y z := by
    apply mul_left_cancel₀ (show (m : ℤ) ≠ 0 by omega)
    linear_combination h + decomp hm x y - decomp hm x (addMod m hm y z) - decomp hm y z
  apply Int.emod_eq_zero_of_dvd
  refine ⟨carryBit m w x * carryBit m y z, ?_⟩
  unfold d3Cyc cyclicCocycle
  linear_combination (w.val : ℤ) * hc - carryBit m y z * decomp hm w x

lemma telescope (m : ℕ) (hm : 2 ≤ m) (β : Fin m → Fin m → ℤ) :
    intSum (fun k => if hk : k < m then
      d2Cyc m (by omega) β ⟨1, by omega⟩ ⟨k, hk⟩ ⟨1, by omega⟩ else 0) m = 0 := by
  let i : Fin m := ⟨1, by omega⟩
  let t (k : ℕ) : Fin m := ⟨k % m, Nat.mod_lt _ (by omega)⟩
  let F (k : ℕ) := β (t k) i - β i (t k)
  have aux (n : ℕ) (hn : n ≤ m) :
      intSum (fun k => if hk : k < m then d2Cyc m (by omega) β i ⟨k, hk⟩ i else 0) n =
        F 0 - F n := by
    induction n with
    | zero => simp [intSum]
    | succ n ih =>
      rw [intSum, ih (by omega), dif_pos (show n < m by omega)]
      have e : t n = ⟨n, by omega⟩ := Fin.ext (Nat.mod_eq_of_lt (by omega))
      have a : addMod m (by omega) i ⟨n, by omega⟩ = t (n+1) := by
        simp [addMod, i, t, Nat.add_comm]
      unfold F d2Cyc
      rw [e, a, show addMod m (by omega) ⟨n, by omega⟩ i = t (n+1) from rfl]
      ring
  have h := aux m le_rfl
  have e : t m = t 0 := by simp [t]
  unfold F at h
  rw [e, sub_self] at h
  exact h

lemma orderProof (m : ℕ) (hm : 2 ≤ m) (r : ℤ) (hr : 1 ≤ r) (hlt : r < (m : ℤ)) :
    ¬ ∃ β : Fin m → Fin m → ℤ, ∀ x y z : Fin m,
      (r * cyclicCocycle m x y z - d2Cyc m (by omega) β x y z) % (m : ℤ) = 0 := by
  rintro ⟨β, hβ⟩
  let i : Fin m := ⟨1, by omega⟩
  let f (k : ℕ) := if hk : k < m then d2Cyc m (by omega) β i ⟨k, hk⟩ i else 0
  have aux (n : ℕ) (hn : n < m) : (m : ℤ) ∣ intSum f n := by
    induction n with
    | zero => simp [intSum]
    | succ n ih =>
      rw [intSum]
      apply dvd_add (ih (by omega))
      have h := Int.dvd_of_emod_eq_zero (hβ i ⟨n, by omega⟩ i)
      have e : cyclicCocycle m i ⟨n, by omega⟩ i = 0 := by
        simp [cyclicCocycle, carryBit, i, Nat.div_eq_of_lt hn]
      rw [e, mul_zero, zero_sub, dvd_neg] at h
      simpa only [f, dif_pos (show n < m by omega)] using h
  have hz : intSum f m = 0 := telescope m hm β
  have he : intSum f (m-1) + f (m-1) = 0 := by
    change intSum f (m-1+1) = 0
    rw [Nat.sub_add_cancel (by omega : 1 ≤ m), hz]
  have hd := dvd_sub (dvd_zero (m : ℤ)) (aux (m-1) (by omega))
  rw [show (0 : ℤ) - intSum f (m-1) = f (m-1) by linarith] at hd
  have h := Int.dvd_of_emod_eq_zero (hβ i ⟨m-1, by omega⟩ i)
  have e : cyclicCocycle m i ⟨m-1, by omega⟩ i = 1 := by
    simp [cyclicCocycle, carryBit, i, Nat.sub_add_cancel (by omega : 1 ≤ m),
      Nat.div_self (by omega : 0 < m)]
  rw [e, mul_one] at h
  simp only [f, dif_pos (show m-1 < m by omega)] at hd
  have hd' := dvd_add h hd
  rw [sub_add_cancel] at hd'
  exact (not_le.mpr hlt) (Int.le_of_dvd (by omega) hd')

lemma scale {A : Type} [AddCommGroup A] (n : ℕ) (a : A) :
    OMA.S_mo_162383.nsmulRec n a = n • a := by
  induction n with
  | zero => simp [OMA.S_mo_162383.nsmulRec]
  | succ n ih => rw [OMA.S_mo_162383.nsmulRec, ih, succ_nsmul]

end OMA.Aux_mo_162383

open OMA.S_mo_162383 OMA.Aux_mo_162383

theorem OMA.solution : type_of% @OMA.S_mo_162383.main := by
  refine ⟨?_, ?_, ⟨?_, ?_, ?_, ?_⟩, cyclic, telescope, orderProof, orderProof 12 (by decide)⟩
  · intro G A B _ _ _ φ
    refine ⟨closed, ?_, ?_, ?_, ?_, ?_⟩
    · intro ω
      exact ⟨fun _ _ => 0, by intros; simp [d2]⟩
    · rintro a b ⟨f, hf⟩
      refine ⟨fun x y => -f x y, ?_⟩
      intro x y z
      have h := hf x y z
      unfold d2 at h ⊢
      rw [show b x y z + -a x y z = -(a x y z + -b x y z) by abel, h]
      dsimp only
      abel
    · rintro a b c ⟨f, hf⟩ ⟨g, hg⟩
      refine ⟨fun x y => f x y + g x y, ?_⟩
      intro x y z
      rw [show a x y z + -c x y z =
        (a x y z + -b x y z) + (b x y z + -c x y z) by abel, hf, hg]
      unfold d2
      dsimp only
      abel
    · intro ω h w x y z
      simpa only [d3, φ.map_add, negMap, φ.map_zero] using congrArg φ.toFun (h w x y z)
    · rintro ω ⟨f, hf⟩
      refine ⟨fun x y => φ.toFun (f x y), ?_⟩
      intro x y z
      dsimp only
      rw [← hf]
      simp only [d2, φ.map_add, negMap]
  · intro G E Q _ _ _ π s hs
    constructor
    · intro ω h w x y z
      simpa only [d3, π.map_add, negMap, hs] using h w x y z
    · intro β
      let f := fun x y => s (β x y)
      refine ⟨fun x y z => s (d2 β x y z) + -d2 f x y z, ?_, ?_⟩
      · intro x y z
        simp only [π.map_add, negMap, hs, d2, f, add_neg_cancel]
      · intro w x y z
        calc
          _ = d3 (fun a b c => s (d2 β a b c)) w x y z + -d3 (d2 f) w x y z := by
            rw [closed f w x y z, neg_zero, add_zero]
          _ = _ := by simp only [d3]; abel
  · intro a b c d
    apply Fin.ext
    simp only [mvMap]
    omega
  · decide
  · decide
  · intro A _ m hm
    constructor
    · intro a ha
      rw [scale] at ha
      refine ⟨fun x => x.val • a, zero_smul ℕ a, ?_, fun _ => one_smul ℕ a⟩
      intro x y
      change ((x.val + y.val) % m) • a = x.val • a + y.val • a
      rw [← add_smul]
      have h := congrArg (fun n : ℕ => n • a) (Nat.mod_add_div (x.val + y.val) m)
      simpa only [add_smul, mul_comm m, mul_smul, ha, smul_zero, add_zero] using h
    · intro f h0 hadd h1
      have aux (n : ℕ) : OMA.S_mo_162383.nsmulRec n (f ⟨1, h1⟩) =
          f ⟨n % m, Nat.mod_lt _ hm⟩ := by
        induction n with
        | zero => simpa [OMA.S_mo_162383.nsmulRec] using h0.symm
        | succ n ih =>
          rw [OMA.S_mo_162383.nsmulRec, ih, ← hadd]
          simp [addMod, Nat.mod_add_mod]
      simpa using (aux m).trans (by simpa using h0)
