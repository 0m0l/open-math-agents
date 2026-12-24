import OMAStatements.S_mo_289045
import Mathlib

open OMA.S_mo_289045
open scoped BigOperators

namespace OMA.P_mo_289045

abbrev fieldOf {k : Type} (F : FieldLike k) [DecidableEq k] : Field k :=
  letI : Add k := ⟨F.add⟩
  letI : Mul k := ⟨F.mul⟩
  letI : Neg k := ⟨F.neg⟩
  letI : Zero k := ⟨F.zero⟩
  letI : One k := ⟨F.one⟩
  letI : Inv k := ⟨fun a => if a = F.zero then F.zero else F.inv a⟩
  Field.ofMinimalAxioms k F.add_assoc F.zero_add F.add_left_neg F.mul_assoc
    F.mul_comm F.one_mul (fun a ha => by change F.mul a (if a = F.zero then F.zero else F.inv a) = F.one; have ha' : a ≠ F.zero := ha; rw [if_neg ha']; exact F.mul_inv_cancel a ha)
    (if_pos rfl) F.left_distrib ⟨F.zero, F.one, F.zero_ne_one⟩

lemma sum_eq {k : Type} (F : FieldLike k) [DecidableEq k] :
    letI := fieldOf F
    ∀ {m : Nat} (f : Fin m → k), finSum F f = ∑ i, f i := by
  letI := fieldOf F
  intro m
  induction m with
  | zero => intro f; simp [finSum]; rfl
  | succ m ih =>
    intro f
    rw [finSum, Fin.sum_univ_castSucc]
    change finSum F (fun i => f i.castSucc) + f (Fin.last m) = _
    rw [ih]

lemma sc_eq {k : Type} (F : FieldLike k) [DecidableEq k] {n : Nat}
    (s : Fin n → Fin n → Fin n → k) (u v : Fin n → k) (l : Fin n) :
    letI := fieldOf F
    scMul F s u v l = ∑ i, ∑ j, u i * v j * s i j l := by
  letI := fieldOf F
  simp only [scMul, sum_eq]
  rfl

end OMA.P_mo_289045

open OMA.P_mo_289045

set_option maxHeartbeats 4000000 in
theorem OMA.solution : type_of% @OMA.S_mo_289045.main := by
  classical
  intro k K F G E n A
  letI := fieldOf F
  letI := fieldOf G
  let e : k →+* K := ⟨⟨⟨E.ι, E.map_one⟩, E.map_mul⟩, E.map_zero, E.map_add⟩
  letI : Algebra k K := e.toAlgebra
  let W : Submodule k (Fin n → k) :=
    { carrier := InCommSubspace A
      zero_mem' := .zero
      add_mem' := InCommSubspace.add
      smul_mem' := InCommSubspace.smul }
  let V : Submodule K (Fin n → K) :=
    { carrier := InExtCommSubspace E A
      zero_mem' := .zero
      add_mem' := InExtCommSubspace.add
      smul_mem' := InExtCommSubspace.smul }
  have tsmul (c : K) (x : Fin n → K) (h : InTensorSubspace E (InCommSubspace A) x) :
      InTensorSubspace E (InCommSubspace A) (c • x) := by
    induction h with
    | zero => change InTensorSubspace E (InCommSubspace A) (c • (0 : Fin n → K)); rw [smul_zero]; exact .zero
    | pure d hw =>
      change InTensorSubspace E (InCommSubspace A) (c • (d • _))
      rw [smul_smul]
      exact .pure _ hw
    | add hx hy ihx ihy =>
      change InTensorSubspace E (InCommSubspace A) (c • (_ + _))
      rw [smul_add]
      exact .add ihx ihy
  let T : Submodule K (Fin n → K) :=
    { carrier := InTensorSubspace E (InCommSubspace A)
      zero_mem' := .zero
      add_mem' := InTensorSubspace.add
      smul_mem' := tsmul }
  let liftVec (u : Fin n → k) : Fin n → K := fun i => e (u i)
  have mapprod (u v : Fin n → k) : liftVec (scMul F A.sc u v) = extMul E A (liftVec u) (liftVec v) := by
    ext l
    simp only [liftVec, extMul, sc_eq, map_sum, map_mul]
    rfl
  have mapcomm (u : Fin n → k) (h : InCommSubspace A u) : liftVec u ∈ V := by
    induction h with
    | zero =>
      convert V.zero_mem using 1
      ext l
      exact E.map_zero
    | comm u v =>
      have h' : vAdd G (extMul E A (liftVec u) (liftVec v)) (vNeg G (extMul E A (liftVec v) (liftVec u))) ∈ V := InExtCommSubspace.comm _ _
      rw [← mapprod, ← mapprod] at h'
      convert h' using 1
      ext l
      change e (_ + -_) = e _ + -(e _)
      simp
    | add hu hv ihu ihv =>
      convert V.add_mem ihu ihv using 1
      ext l
      exact e.map_add _ _
    | smul c hu ihu =>
      convert V.smul_mem (e c) ihu using 1
      ext l
      exact e.map_mul _ _
  have teq (x : Fin n → K) : x ∈ V ↔ x ∈ T := by
    constructor
    · intro hx
      change InExtCommSubspace E A x at hx
      induction hx with
      | zero => exact T.zero_mem
      | add hu hv ihu ihv => exact T.add_mem ihu ihv
      | smul c hu ihu => exact T.smul_mem c ihu
      | comm u v =>
        let b (i : Fin n) : Fin n → k := fun j => if j = i then 1 else 0
        have hb (i j : Fin n) : scMul F A.sc (b i) (b j) = fun l => A.sc i j l := by
          ext l
          simp [sc_eq, b, Finset.sum_ite_eq', Finset.sum_ite_eq]
        have hg (i j : Fin n) : (fun l => e (A.sc i j l - A.sc j i l)) ∈ T := by
          have h := InCommSubspace.comm (A := A) (b i) (b j)
          rw [hb, hb] at h
          have h' := InTensorSubspace.pure (E := E) (G.one) h
          change (1 : K) • (fun l => e (A.sc i j l + - A.sc j i l)) ∈ T at h'
          simpa only [one_smul, sub_eq_add_neg] using h'
        have hs := T.sum_mem (t := Finset.univ) (fun i _ => T.sum_mem (t := Finset.univ) (fun j _ => T.smul_mem (u i * v j) (hg i j)))
        convert hs using 1
        ext l
        change extMul E A u v l + - extMul E A v u l = _
        simp only [extMul, sc_eq, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sub, mul_sub, Finset.sum_sub_distrib]
        rw [← sub_eq_add_neg, Finset.sum_comm (f := fun i j => v i * u j * E.ι (A.sc i j l))]
        simp only [mul_comm (v _) (u _)]
        rfl
    · intro hx
      change InTensorSubspace E (InCommSubspace A) x at hx
      induction hx with
      | zero => exact V.zero_mem
      | pure c hw => exact V.smul_mem c (mapcomm _ hw)
      | add hx hy ihx ihy => exact V.add_mem ihx ihy
  have descent (S : (Fin n → K) → Prop) (hS : IsNonzeroExtRightIdeal E A S)
      (hST : ∀ x, S x → InTensorSubspace E (InCommSubspace A) x) :
      ∃ L, IsMinimalRightIdeal A L ∧ ∀ u, L u → InCommSubspace A u := by
    obtain ⟨x, hx, hn⟩ := hS.2
    have hn' : ∃ i, x i ≠ 0 := by
      by_contra! h
      apply hn
      funext i
      exact h i
    obtain ⟨i, hi⟩ := hn'
    obtain ⟨f, hf⟩ := Module.Projective.exists_dual_ne_zero k hi
    let p (z : Fin n → K) : Fin n → k := fun j => f (z j)
    have fm (z : K) (a : k) : f (z * e a) = f z * a := by
      rw [mul_comm z, mul_comm (f z)]
      change f (a • z) = a • f z
      exact f.map_smul a z
    have pc (z : Fin n → K) (hz : z ∈ T) : p z ∈ W := by
      change InTensorSubspace E (InCommSubspace A) z at hz
      induction hz with
      | zero =>
        change p (0 : Fin n → K) ∈ W
        convert W.zero_mem using 1
        ext j
        exact f.map_zero
      | pure c hw =>
        change p (c • liftVec _) ∈ W
        convert W.smul_mem (f c) hw using 1
        ext j
        exact fm _ _
      | add hx hy ihx ihy =>
        change p (_ + _) ∈ W
        convert W.add_mem ihx ihy using 1
        ext j
        exact f.map_add _ _
    have pm (z : Fin n → K) (a : Fin n → k) : p (extMul E A z (liftVec a)) = scMul F A.sc (p z) a := by
      ext l
      simp only [p, extMul, sc_eq, liftVec, map_sum]
      change ∑ i, ∑ j, f (z i * e (a j) * e (A.sc i j l)) = _
      simp only [fm]
    let I : (Fin n → k) → Prop := fun u => ∃ z, S z ∧ p z = u
    have hI : IsNonzeroRightIdeal A I := by
      refine ⟨⟨⟨_, hS.1.1, ?_⟩, ?_, ?_, ?_⟩, ⟨p x, ⟨x, hx, rfl⟩, ?_⟩⟩
      · funext j; exact f.map_zero
      · rintro u v ⟨z, hz, rfl⟩ ⟨w, hw, rfl⟩
        exact ⟨_, hS.1.2.1 z w hz hw, funext fun j => f.map_add _ _⟩
      · rintro c u ⟨z, hz, rfl⟩
        refine ⟨_, hS.1.2.2.1 (e c) z hz, funext fun j => ?_⟩
        change f (e c * z j) = c * f (z j)
        rw [mul_comm (e c), fm, mul_comm]
      · rintro u a ⟨z, hz, rfl⟩
        exact ⟨_, hS.1.2.2.2 z (liftVec a) hz, pm z a⟩
      · intro h; exact hf (congrFun h i)
    have hIW : ∀ u, I u → InCommSubspace A u := by
      rintro u ⟨z, hz, rfl⟩
      exact pc z (hST z hz)
    let sub (J : (Fin n → k) → Prop) (h : IsRightIdeal A J) : Submodule k (Fin n → k) :=
      { carrier := J
        zero_mem' := h.1
        add_mem' := h.2.1 _ _
        smul_mem' := h.2.2.1 }
    let P (L : Submodule k (Fin n → k)) := IsNonzeroRightIdeal A (fun u => u ∈ L) ∧ L ≤ W
    obtain ⟨L, hm⟩ := exists_minimalFor_of_wellFoundedLT P (fun L => Module.finrank k L) ⟨sub I hI.1, hI, hIW⟩
    refine ⟨fun u => u ∈ L, ⟨hm.1.1, ?_⟩, hm.1.2⟩
    intro J hJ hJL u hu
    let J' := sub J hJ.1
    have hj : J' ≤ L := hJL
    have hp : P J' := ⟨hJ, fun v hv => hm.1.2 (hj hv)⟩
    have he : J' = L := Submodule.eq_of_le_of_finrank_le hj (hm.2 hp (Submodule.finrank_mono hj))
    change u ∈ J'
    rw [he]
    exact hu
  refine ⟨fun x => teq x, descent, ?_⟩
  intro h S hS hSV
  obtain ⟨L, hL, hLW⟩ := descent S hS (fun x hx => (teq x).1 (hSV x hx))
  exact h L hL.1 hLW
