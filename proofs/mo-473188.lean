import OMAStatements.S_mo_473188
import Mathlib

open OMA.S_mo_473188

namespace OMA.P_mo_473188

instance (R : RingStruct) : AddCommMonoid R.Carrier := { R with nsmul := @nsmulRec _ ⟨R.zero⟩ ⟨R.add⟩, nsmul_zero := fun _ => rfl, nsmul_succ := fun _ _ => rfl }

instance (R : RingStruct) : AddCommMonoid (regLeftMod R).Carrier :=
  inferInstanceAs (AddCommMonoid R.Carrier)

lemma hom_zero {R : RingStruct} {M N : LeftMod R} (f : ModHom R M N) :
    f.toFun M.zero = N.zero := by
  have h := f.map_add M.zero M.zero
  rw [M.zero_add] at h
  have hh := congrArg (N.add (N.neg (f.toFun M.zero))) h
  rwa [N.add_left_neg, ← N.add_assoc, N.add_left_neg, N.zero_add, eq_comm] at hh

lemma sum_eq (R : RingStruct) (n : Nat) (u : Fin n → R.Carrier) :
    ringFinSum R n u = ∑ i, u i := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Fin.sum_univ_castSucc, ← ih]; rfl

lemma expand {R : RingStruct} {M : LeftMod R} (B : DualBasis R M)
    (p : ModHom R M (regLeftMod R)) (x : M.Carrier) :
    (p.toFun x : R.Carrier) = ∑ i, R.mul ((B.coord i).toFun x) (p.toFun (B.basis i)) := by
  have h : ∀ n u, p.toFun (modFinSum R M n u) = ∑ i, (p.toFun (u i) : R.Carrier) := by
    intro n u
    induction n with
    | zero => exact hom_zero p
    | succ n ih => rw [Fin.sum_univ_castSucc, ← ih]; exact p.map_add _ _
  conv_lhs => rw [← B.recon x, h]
  exact Finset.sum_congr rfl fun _ _ => p.map_smul _ _

lemma cyclic (R : RingStruct) (M N : LeftMod R)
    (BM : DualBasis R M) (BN : DualBasis R N)
    (f : ModHom R M N) (g : ModHom R N M) :
    hsTrace R N BN (modHomComp R f g) = hsTrace R M BM (modHomComp R g f) := by
  unfold hsTrace modHomComp
  apply Quot.sound
  erw [sum_eq, sum_eq,
    Finset.sum_congr rfl fun j _ => expand BM (modHomComp R (BN.coord j) f) (g.toFun (BN.basis j)),
    Finset.sum_congr rfl fun i _ => expand BN (modHomComp R (BM.coord i) g) (f.toFun (BM.basis i)),
    Finset.sum_comm]
  let c : AddCon R.Carrier := ⟨⟨HH0Rel R, .refl, .symm, .trans⟩, .add_congr⟩
  exact c.finset_sum _ fun _ _ => c.finset_sum _ fun _ _ => .comm _ _

lemma trace_rel (x y : mat2Ring.Carrier) (h : HH0Rel mat2Ring x y) : x.a + x.d = y.a + y.d := by
  induction h with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih ih' => exact ih.trans ih'
  | add_congr _ _ ih ih' =>
    change _ + _ + (_ + _) = _ + _ + (_ + _)
    omega
  | comm a b =>
    change a.a * b.a + a.b * b.c + (a.c * b.b + a.d * b.d) =
      b.a * a.a + b.b * a.c + (b.c * a.b + b.d * a.d)
    ring

lemma single_vanish (k n : Int) (h : n ≠ k) :
    CohomVanishesAt (singleDegComplex k) n := by
  refine Quot.ind fun x => congrArg _ (Subtype.ext ?_)
  have : Subsingleton ((singleDegComplex k).obj n).Carrier := by
    simp only [singleDegComplex, if_neg h]
    exact ⟨fun _ _ => rfl⟩
  exact Subsingleton.elim _ _

end OMA.P_mo_473188

open OMA.P_mo_473188

theorem OMA.solution : type_of% @OMA.S_mo_473188.main := by
  refine ⟨?_, ?_, cyclic, ?_, ?_⟩
  · intro A B φ ha hb n hn c
    by_cases h : n < 0
    · rw [ha n h c]
      exact congrArg (Quot.mk _) (Subtype.ext (φ.f n).map_zero)
    · exact hb n (by omega) _
  · intro R M B B' f g
    refine ⟨?_, ?_, cyclic R M M B' B f (modHomId R M)⟩
    · exact congrArg (hh0Mk R) ((sum_eq ..).trans (Finset.sum_eq_zero fun _ _ => hom_zero _))
    · refine congrArg (hh0Mk R) (?_ : _ = R.add _ _)
      erw [sum_eq, sum_eq, sum_eq]
      exact (Finset.sum_congr rfl fun i _ => (B.coord i).map_add _ _).trans Finset.sum_add_distrib
  · refine ⟨⟨⟨0,1,0,0⟩, ⟨0,0,1,0⟩, fun h => ?_⟩, fun h => ?_⟩
    · have := congrArg Mat2.a h
      contradiction
    · have := congrArg (Quot.lift (fun x : mat2Ring.Carrier => x.a + x.d) trace_rel) h
      contradiction
  · have nz : ∀ (k : Int) (z : ((singleDegComplex k).obj k).Carrier),
        z ≠ ((singleDegComplex k).obj k).zero → ∃ c : Cohom (singleDegComplex k) k,
          cohomMap (idCochainMap (singleDegComplex k)) k c ≠ cohomZero (singleDegComplex k) k := by
      intro k z hz
      refine ⟨Quot.mk _ ⟨z, rfl⟩, fun h => hz (congrArg (Quot.lift
        (fun x : Cocycle (singleDegComplex k) k => x.1) ?_) h)⟩
      rintro x y ⟨w, hw⟩
      have e : ∀ (C : CochainComplex) m (h : m = k), h ▸ (C.obj m).zero = (C.obj k).zero := by
        rintro C _ rfl; rfl
      change (Int.sub_add_cancel k 1 ▸ ((singleDegComplex k).obj (k-1+1)).zero) = _ at hw
      rw [e (singleDegComplex k)] at hw
      have hh := congrArg (fun a => ((singleDegComplex k).obj k).add a y.1) hw
      rwa [AbGroup.zero_add, AbGroup.add_assoc, AbGroup.add_left_neg, AbGroup.add_zero, eq_comm] at hh
    have o : (1 : Int) ≠ 0 := by decide
    exact ⟨⟨fun n hn => single_vanish _ _ (by omega), nz (-1) (1 : Int) o⟩,
      ⟨fun n hn => single_vanish _ _ (by omega), nz 1 (1 : Int) o⟩⟩
