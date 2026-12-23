import OMAStatements.S_mo_473188
import Mathlib

open OMA.S_mo_473188

namespace OMA.P_mo_473188

lemma hom_zero {R : RingStruct} {M N : LeftMod R} (f : ModHom R M N) :
    f.toFun M.zero = N.zero := by
  have h := f.map_add M.zero M.zero
  rw [M.zero_add] at h
  have hh := congrArg (N.add (N.neg (f.toFun M.zero))) h
  rwa [N.add_left_neg, ← N.add_assoc, N.add_left_neg, N.zero_add, eq_comm] at hh

lemma map_sum {R : RingStruct} {M N : LeftMod R} (f : ModHom R M N)
    (n : Nat) (u : Fin n → M.Carrier) :
    f.toFun (modFinSum R M n u) = modFinSum R N n (fun i => f.toFun (u i)) := by
  induction n with
  | zero => exact hom_zero f
  | succ n ih => simp only [modFinSum, f.map_add, ih]

lemma sum_zero (R : RingStruct) (n : Nat) :
    ringFinSum R n (fun _ => R.zero) = R.zero := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [ringFinSum, ih, R.zero_add]

lemma sum_add (R : RingStruct) (n : Nat) (u v : Fin n → R.Carrier) :
    ringFinSum R n (fun i => R.add (u i) (v i)) =
      R.add (ringFinSum R n u) (ringFinSum R n v) := by
  induction n with
  | zero => exact (R.zero_add _).symm
  | succ n ih =>
    simp only [ringFinSum, ih]
    rw [R.add_assoc, R.add_assoc]
    congr 1
    rw [← R.add_assoc, R.add_comm (ringFinSum R n (fun i => v i.castSucc)), R.add_assoc]

lemma sum_swap (R : RingStruct) (n m : Nat) (u : Fin n → Fin m → R.Carrier) :
    ringFinSum R n (fun i => ringFinSum R m (u i)) =
      ringFinSum R m (fun j => ringFinSum R n (fun i => u i j)) := by
  induction n with
  | zero => exact (sum_zero R m).symm
  | succ n ih =>
    simp only [ringFinSum, ih]
    rw [sum_add]

lemma sum_rel (R : RingStruct) (n : Nat) (u v : Fin n → R.Carrier)
    (h : ∀ i, HH0Rel R (u i) (v i)) :
    HH0Rel R (ringFinSum R n u) (ringFinSum R n v) := by
  induction n with
  | zero => exact HH0Rel.refl _
  | succ n ih => exact HH0Rel.add_congr (ih _ _ (fun i => h i.castSucc)) (h _)

lemma reg_sum (R : RingStruct) (n : Nat) (u : Fin n → R.Carrier) :
    modFinSum R (regLeftMod R) n u = ringFinSum R n u := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change R.add (modFinSum R (regLeftMod R) n (fun i => u i.castSucc)) (u (Fin.last n)) =
      R.add (ringFinSum R n (fun i => u i.castSucc)) (u (Fin.last n))
    rw [ih]

lemma expand {R : RingStruct} {M N : LeftMod R} (B : DualBasis R M)
    (f : ModHom R M N) (p : ModHom R N (regLeftMod R)) (x : M.Carrier) :
    p.toFun (f.toFun x) =
      ringFinSum R B.rank (fun i => R.mul ((B.coord i).toFun x) (p.toFun (f.toFun (B.basis i)))) := by
  conv_lhs => rw [← B.recon x]
  rw [map_sum, map_sum]
  refine (reg_sum R B.rank (fun i => p.toFun (f.toFun
    (M.smul ((B.coord i).toFun x) (B.basis i))))).trans ?_
  apply congrArg (ringFinSum R B.rank)
  funext i
  exact (congrArg p.toFun (f.map_smul ((B.coord i).toFun x) (B.basis i))).trans
    (p.map_smul ((B.coord i).toFun x) (f.toFun (B.basis i)))

lemma cyclic (R : RingStruct) (M N : LeftMod R)
    (BM : DualBasis R M) (BN : DualBasis R N)
    (f : ModHom R M N) (g : ModHom R N M) :
    hsTrace R N BN (modHomComp R f g) = hsTrace R M BM (modHomComp R g f) := by
  unfold hsTrace
  simp only [modHomComp]
  apply Quot.sound
  let u : Fin BN.rank → Fin BM.rank → R.Carrier :=
    fun j i => R.mul ((BM.coord i).toFun (g.toFun (BN.basis j)))
      ((BN.coord j).toFun (f.toFun (BM.basis i)))
  let v : Fin BN.rank → Fin BM.rank → R.Carrier :=
    fun j i => R.mul ((BN.coord j).toFun (f.toFun (BM.basis i)))
      ((BM.coord i).toFun (g.toFun (BN.basis j)))
  have h1 : ringFinSum R BN.rank (fun j => (BN.coord j).toFun (f.toFun (g.toFun (BN.basis j)))) =
      ringFinSum R BN.rank (fun j => ringFinSum R BM.rank (u j)) := by
    congr 1
    funext j
    exact expand BM f (BN.coord j) (g.toFun (BN.basis j))
  have h2 : ringFinSum R BM.rank (fun i => (BM.coord i).toFun (g.toFun (f.toFun (BM.basis i)))) =
      ringFinSum R BM.rank (fun i => ringFinSum R BN.rank (fun j => v j i)) := by
    congr 1
    funext i
    exact expand BN g (BM.coord i) (f.toFun (BM.basis i))
  rw [h1, h2, ← sum_swap R BN.rank BM.rank v]
  exact sum_rel R _ _ _ (fun j => sum_rel R _ _ _ (fun i => HH0Rel.comm _ _))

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
  intro c
  refine Quot.inductionOn c ?_
  intro x
  have he : Subsingleton ((singleDegComplex k).obj n).Carrier := by
    simp only [singleDegComplex, if_neg h]
    exact inferInstanceAs (Subsingleton Unit)
  change Quot.mk _ x = Quot.mk _ _
  congr 1
  exact Subtype.ext (Subsingleton.elim _ _)

lemma cast_zero (C : CochainComplex) (m n : Int) (h : m = n) :
    h ▸ (C.obj m).zero = (C.obj n).zero := by
  cases h
  rfl

lemma single_nonzero (k : Int) (z : ((singleDegComplex k).obj k).Carrier)
    (hz : z ≠ ((singleDegComplex k).obj k).zero) :
    ∃ c : Cohom (singleDegComplex k) k,
      cohomMap (idCochainMap (singleDegComplex k)) k c ≠ cohomZero (singleDegComplex k) k := by
  let C := singleDegComplex k
  let t : Cocycle C k := ⟨z, rfl⟩
  let q : Cohom C k → (C.obj k).Carrier := Quot.lift (fun x => x.1) (by
    intro x y h
    obtain ⟨w, hw⟩ := h
    change (Int.sub_add_cancel k 1 ▸ (C.obj (k-1+1)).zero) = _ at hw
    rw [cast_zero C] at hw
    have hh := congrArg (fun a => (C.obj k).add a y.1) hw
    rwa [(C.obj k).zero_add, (C.obj k).add_assoc, (C.obj k).add_left_neg, (C.obj k).add_zero, eq_comm] at hh)
  refine ⟨Quot.mk _ t, ?_⟩
  intro h
  exact hz (congrArg q h)

end OMA.P_mo_473188

open OMA.P_mo_473188

theorem OMA.solution : type_of% @OMA.S_mo_473188.main := by
  refine ⟨?_, ?_, cyclic, ?_, ?_⟩
  · intro A B φ ha hb n hn c
    by_cases h : n < 0
    · rw [ha n h c]
      unfold cohomZero cohomMap
      apply congrArg (Quot.mk (CoboundaryRel B n))
      apply Subtype.ext
      exact (φ.f n).map_zero
    · exact hb n (by omega) _
  · intro R M B B' f g
    refine ⟨?_, ?_, ?_⟩
    · unfold hsTrace hh0Zero
      simp only [modHomZero, hom_zero]
      change hh0Mk R (ringFinSum R B.rank (fun _ => R.zero)) = hh0Mk R R.zero
      rw [sum_zero]
    · unfold hsTrace
      simp only [modHomAdd, ModHom.map_add]
      change hh0Mk R (ringFinSum R B.rank (fun i => R.add
        ((B.coord i).toFun (f.toFun (B.basis i)))
        ((B.coord i).toFun (g.toFun (B.basis i))))) = _
      exact congrArg (hh0Mk R) (sum_add R B.rank
        (fun i => (B.coord i).toFun (f.toFun (B.basis i)))
        (fun i => (B.coord i).toFun (g.toFun (B.basis i))))
    · exact cyclic R M M B' B f (modHomId R M)
  · refine ⟨⟨⟨0,1,0,0⟩, ⟨0,0,1,0⟩, ?_⟩, ?_⟩
    · intro h
      have hh := congrArg Mat2.a h
      contradiction
    · intro h
      have hh := congrArg (Quot.lift (fun x : mat2Ring.Carrier => x.a + x.d) trace_rel) h
      contradiction
  · exact ⟨⟨fun n hn => single_vanish _ _ (by omega), single_nonzero _ (1 : Int) (by change (1 : Int) ≠ 0; decide)⟩,
           ⟨fun n hn => single_vanish _ _ (by omega), single_nonzero _ (1 : Int) (by change (1 : Int) ≠ 0; decide)⟩⟩
