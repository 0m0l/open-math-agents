import OMAStatements.S_mo_162383
import Mathlib

namespace OMA.P_mo_162383
open OMA.S_mo_162383

def toHom {A B : Type} [AddCommGroup A] [AddCommGroup B] (φ : AbHom A B) : A →+ B :=
  AddMonoidHom.mk' φ.toFun φ.map_add

lemma hom_neg {A B : Type} [AddCommGroup A] [AddCommGroup B] (φ : AbHom A B) (a : A) :
    φ.toFun (-a) = -φ.toFun a := (toHom φ).map_neg a

lemma d3d2 {G A : Type} [Group G] [AddCommGroup A] (β : G → G → A) (w x y z : G) :
    d3 (d2 β) w x y z = 0 := by
  simp only [d3, d2, mul_assoc]; abel

lemma d3_hom {G A B : Type} [Group G] [AddCommGroup A] [AddCommGroup B] (φ : AbHom A B)
    (ω : G → G → G → A) (w x y z : G) :
    d3 (fun a b c => φ.toFun (ω a b c)) w x y z = φ.toFun (d3 ω w x y z) := by
  simp only [d3, φ.map_add, hom_neg]

lemma d2_hom {G A B : Type} [Group G] [AddCommGroup A] [AddCommGroup B] (φ : AbHom A B)
    (β : G → G → A) (x y z : G) :
    d2 (fun a b => φ.toFun (β a b)) x y z = φ.toFun (d2 β x y z) := by
  simp only [d2, φ.map_add, hom_neg]

lemma nsR_eq {A : Type} [AddCommGroup A] (n : Nat) (a : A) :
    OMA.S_mo_162383.nsmulRec n a = n • a := by
  induction n with
  | zero => simp [OMA.S_mo_162383.nsmulRec]
  | succ n ih => simp [OMA.S_mo_162383.nsmulRec, ih, succ_nsmul]

lemma addMod_eq (m : Nat) (hm : 0 < m) (x y : Fin m) :
    haveI : NeZero m := ⟨by omega⟩
    addMod m hm x y = x + y := by
  apply Fin.ext; simp [addMod, Fin.val_add]

lemma diag (m : Nat) (hm : 2 ≤ m) (β : Fin m → Fin m → Int) :
    ∑ k : Fin m, d2Cyc m (by omega) β ⟨1, by omega⟩ k ⟨1, by omega⟩ = 0 := by
  haveI : NeZero m := ⟨by omega⟩
  simp only [d2Cyc, addMod_eq, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have e1 : ∑ k : Fin m, β (⟨1, by omega⟩ + k) ⟨1, by omega⟩ = ∑ k : Fin m, β k ⟨1, by omega⟩ :=
    Fintype.sum_equiv (Equiv.addLeft (⟨1, by omega⟩ : Fin m)) _ _ (fun _ => rfl)
  have e2 : ∑ k : Fin m, β ⟨1, by omega⟩ (k + ⟨1, by omega⟩) = ∑ k : Fin m, β ⟨1, by omega⟩ k :=
    Fintype.sum_equiv (Equiv.addRight (⟨1, by omega⟩ : Fin m)) _ _ (fun _ => rfl)
  rw [e1, e2]; ring

lemma intSum_eq (f : Nat → Int) (n : Nat) : intSum f n = ∑ k ∈ Finset.range n, f k := by
  induction n with
  | zero => rfl
  | succ n ih => rw [intSum, ih, Finset.sum_range_succ]

lemma carry_sum (m : Nat) (hm : 2 ≤ m) :
    ∑ k : Fin m, cyclicCocycle m ⟨1, by omega⟩ k ⟨1, by omega⟩ = 1 := by
  rw [Finset.sum_eq_single (⟨m - 1, by omega⟩ : Fin m)]
  · simp only [cyclicCocycle, carryBit]
    have : (m - 1 + 1) / m = 1 := by rw [Nat.sub_add_cancel (by omega), Nat.div_self (by omega)]
    simp [this]
  · intro k _ hk
    have hk' : k.val ≠ m - 1 := fun h => hk (Fin.ext h)
    have : (k.val + 1) / m = 0 := Nat.div_eq_of_lt (by omega)
    simp [cyclicCocycle, carryBit, this]
  · simp

end OMA.P_mo_162383

open OMA.S_mo_162383 OMA.P_mo_162383 in
/-- Bar-complex algebra (d3∘d2 = 0 via abel, additive maps commute with d2,d3); Bockstein via
η = s∘d2β - d2(s∘β); explicit mod arithmetic for the Mayer–Vietoris map; n•a torsion duality;
carry cocycle d3 ω = m·c(w,x)c(y,z); the diagonal sum of any coboundary telescopes to 0 while
r·ω sums to r. -/
theorem OMA.solution : type_of% @OMA.S_mo_162383.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro G A B _ _ _ φ
    refine ⟨fun β => d3d2 β, fun ω => ⟨fun _ _ => 0, fun x y z => by simp [d2]⟩,
      fun ω1 ω2 ⟨β, hβ⟩ => ⟨fun a b => -β a b, fun x y z => ?_⟩,
      fun ω1 ω2 ω3 ⟨β1, h1⟩ ⟨β2, h2⟩ => ⟨fun a b => β1 a b + β2 a b, fun x y z => ?_⟩,
      fun ω hω w x y z => ?_, fun ω ⟨β, hβ⟩ => ⟨fun a b => φ.toFun (β a b), fun x y z => ?_⟩⟩
    · have := hβ x y z
      simp only [d2] at this ⊢
      rw [show ω2 x y z + -ω1 x y z = -(ω1 x y z + -ω2 x y z) by abel, this]
      abel
    · have e1 := h1 x y z
      have e2 := h2 x y z
      simp only [d2] at e1 e2 ⊢
      rw [show ω1 x y z + -ω3 x y z = (ω1 x y z + -ω2 x y z) + (ω2 x y z + -ω3 x y z) by abel,
        e1, e2]
      abel
    · rw [d3_hom, hω, φ.map_zero]
    · rw [d2_hom, hβ]
  · intro G E Q _ _ _ π s hs
    refine ⟨fun ω hω w x y z => ?_, fun β => ?_⟩
    · rw [← d3_hom, show (fun a b c => π.toFun (s (ω a b c))) = ω from by funext a b c; exact hs _]
      exact hω w x y z
    · refine ⟨fun a b c => s (d2 β a b c) + -(d2 (fun a b => s (β a b)) a b c), fun x y z => ?_,
        fun w x y z => ?_⟩
      · rw [π.map_add, hom_neg, ← d2_hom π (fun a b => s (β a b)), hs]
        have : (fun a b => π.toFun (s (β a b))) = β := by funext a b; exact hs _
        rw [this]; abel
      · have := d3d2 (fun a b => s (β a b)) w x y z
        simp only [d3] at this ⊢
        rw [← sub_eq_zero]
        rw [← this]
        abel
  · refine ⟨fun a1 a2 b1 b2 => ?_, by decide, by decide, fun A _ m hm => ⟨?_, ?_⟩⟩
    · apply Fin.ext; simp only [mvMap]; omega
    · intro a ha
      rw [nsR_eq] at ha
      refine ⟨fun k => (k.val : Nat) • a, by simp, fun x y => ?_, fun h1 => by simp⟩
      simp only [addMod]
      rw [← add_nsmul]
      conv_rhs => rw [← Nat.mod_add_div (x.val + y.val) m]
      rw [add_nsmul, mul_nsmul, ha, nsmul_zero, add_zero]
    · intro f h0 hadd h1
      rw [nsR_eq]
      have key : ∀ k : Nat, f ⟨k % m, Nat.mod_lt _ hm⟩ = k • f ⟨1, h1⟩ := by
        intro k
        induction k with
        | zero => simp [h0]
        | succ k ih =>
          have : (⟨(k + 1) % m, Nat.mod_lt _ hm⟩ : Fin m) =
              addMod m hm ⟨k % m, Nat.mod_lt _ hm⟩ ⟨1, h1⟩ := by
            apply Fin.ext; simp [addMod, Nat.mod_add_mod]
          rw [this, hadd, ih, succ_nsmul]
      rw [← key m]
      simp [h0]
  · have part_a : ∀ (m : Nat) (hm : 0 < m) (w x y z : Fin m),
        d3Cyc m hm (cyclicCocycle m) w x y z % (m : Int) = 0 := by
      intro m hm w x y z
      apply Int.emod_eq_zero_of_dvd
      simp only [d3Cyc, cyclicCocycle, carryBit, addMod]
      have h1 : (((w.val + x.val) % m : Nat) : Int) =
          w.val + x.val - m * (((w.val + x.val) / m : Nat) : Int) := by
        have := Nat.mod_add_div (w.val + x.val) m
        have : (((w.val + x.val) % m : Nat) : Int) + m * (((w.val + x.val) / m : Nat) : Int) =
            w.val + x.val := by exact_mod_cast this
        linarith
      have hK : ∀ a b c : Nat, (a + b) / m + ((a + b) % m + c) / m = (a + b + c) / m := by
        intro a b c
        rw [show a + b + c = ((a + b) % m + c) + m * ((a + b) / m) by
          have := Nat.mod_add_div (a + b) m; omega]
        rw [Nat.add_mul_div_left _ _ hm]; ring
      have hK' : ∀ a b c : Nat, (b + c) / m + (a + (b + c) % m) / m = (a + b + c) / m := by
        intro a b c
        rw [show a + b + c = (a + (b + c) % m) + m * ((b + c) / m) by
          have := Nat.mod_add_div (b + c) m; omega]
        rw [Nat.add_mul_div_left _ _ hm]; ring
      have h2 : ((((x.val + y.val) / m : Nat) : Int) +
          ((((x.val + y.val) % m + z.val) / m : Nat) : Int)) =
          ((((y.val + z.val) / m : Nat) : Int) +
          (((x.val + (y.val + z.val) % m) / m : Nat) : Int)) := by
        have := (hK x.val y.val z.val).trans (hK' x.val y.val z.val).symm
        exact_mod_cast this
      refine ⟨(((w.val + x.val) / m : Nat) : Int) * (((y.val + z.val) / m : Nat) : Int), ?_⟩
      linear_combination (-((((y.val + z.val) / m : Nat) : Int))) * h1 + (w.val : Int) * h2
    have part_c : ∀ (m : Nat) (hm : 2 ≤ m) (r : Int), 1 ≤ r → r < (m : Int) →
        ¬ ∃ β : Fin m → Fin m → Int, ∀ x y z : Fin m,
          (r * cyclicCocycle m x y z - d2Cyc m (by omega) β x y z) % (m : Int) = 0 := by
      rintro m hm r hr1 hr2 ⟨β, hβ⟩
      have hd : (m : Int) ∣ ∑ k : Fin m, (r * cyclicCocycle m ⟨1, by omega⟩ k ⟨1, by omega⟩ -
          d2Cyc m (by omega) β ⟨1, by omega⟩ k ⟨1, by omega⟩) :=
        Finset.dvd_sum fun k _ => Int.dvd_of_emod_eq_zero (hβ _ _ _)
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, carry_sum m hm, diag m hm β] at hd
      have hd' : (m : Int) ∣ r := by simpa using hd
      have := Int.le_of_dvd (by omega : 0 < r) hd'
      omega
    refine ⟨part_a, fun m hm β => ?_, part_c, fun r h1 h2 => part_c 12 (by norm_num) r h1 h2⟩
    rw [intSum_eq, Finset.sum_range (fun k => if hk : k < m then
      d2Cyc m (by omega) β ⟨1, by omega⟩ ⟨k, hk⟩ ⟨1, by omega⟩ else 0)]
    simp only [Fin.is_lt, dite_true]
    exact diag m hm β
