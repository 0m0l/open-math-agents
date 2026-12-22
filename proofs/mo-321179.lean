import OMAStatements.S_mo_321179
import Mathlib

-- Problem: mo-321179
-- Upstream: https://mathoverflow.net/questions/321179
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_321179
open OMA.S_mo_321179

abbrev fieldOf (K : BaseField) : Field K.Carrier := by
  letI := K.decEq
  letI : Add K.Carrier := ⟨K.add⟩
  letI : Mul K.Carrier := ⟨K.mul⟩
  letI : Neg K.Carrier := ⟨K.neg⟩
  letI : Zero K.Carrier := ⟨K.zero⟩
  letI : One K.Carrier := ⟨K.one⟩
  letI : Inv K.Carrier := ⟨fun x => if x = K.zero then K.zero else K.inv x⟩
  exact Field.ofMinimalAxioms K.Carrier K.add_assoc K.zero_add
    (fun a => (K.add_comm _ _).trans (K.add_neg a))
    K.mul_assoc K.mul_comm K.one_mul
    (fun a ha => by
      change K.mul a (if a = K.zero then K.zero else K.inv a) = K.one
      change a ≠ K.zero at ha
      rw [if_neg ha, K.mul_comm, K.mul_inv_cancel a ha])
    (by change (if K.zero = K.zero then K.zero else K.inv K.zero) = K.zero; simp)
    K.left_distrib ⟨K.one, K.zero, K.one_ne_zero⟩

abbrev groupOf {K : BaseField} (B : GradedAlg K) : AddCommGroup B.Carrier := by
  letI : Add B.Carrier := ⟨B.add⟩
  letI : Neg B.Carrier := ⟨B.neg⟩
  letI : Zero B.Carrier := ⟨B.zero⟩
  letI : AddGroup B.Carrier := AddGroup.ofLeftAxioms B.add_assoc B.zero_add
    (fun a => (B.add_comm _ _).trans (B.add_neg a))
  exact { ‹AddGroup B.Carrier› with add_comm := B.add_comm }

abbrev moduleOf {K : BaseField} (B : GradedAlg K) :
    letI := fieldOf K
    letI := groupOf B
    Module K.Carrier B.Carrier := by
  letI := fieldOf K
  letI := groupOf B
  letI : SMul K.Carrier B.Carrier := ⟨B.smul⟩
  exact { smul := B.smul, one_smul := B.one_smul, mul_smul := B.mul_smul,
          smul_zero := B.smul_zero, smul_add := B.smul_add,
          add_smul := B.add_smul, zero_smul := B.zero_smul }

theorem add_zero' {K : BaseField} (B : GradedAlg K) (x : B.Carrier) :
    B.add x B.zero = x := (B.add_comm _ _).trans (B.zero_add _)

theorem combo_ofFn {K : BaseField} (B : GradedAlg K) {n : Nat}
    (c : Fin n → K.Carrier) (v : Fin n → B.Carrier) :
    letI := fieldOf K
    letI := groupOf B
    letI := moduleOf B
    linComb B ((List.ofFn c).zip (List.ofFn v)) = ∑ i, c i • v i := by
  let _ := fieldOf K
  let _ := groupOf B
  let _ := moduleOf B
  induction n with
  | zero => simp [List.ofFn_zero, linComb]; rfl
  | succ n ih =>
    rw [List.ofFn_succ, List.ofFn_succ, List.zip_cons_cons, linComb, Fin.sum_univ_succ, ih]
    rfl

theorem list_indep_le_span {K : BaseField} (B : GradedAlg K) (vs ws : List B.Carrier)
    (hv : LinIndep B vs) (hs : ∀ v ∈ vs, InSpan B ws v) : vs.length ≤ ws.length := by
  classical
  let _ := fieldOf K
  let _ := groupOf B
  let _ := moduleOf B
  let S := Submodule.span K.Carrier (Set.range ws.get)
  have hm : ∀ v ∈ vs, v ∈ S := by
    intro v hv'
    obtain ⟨cs, hlen, hc⟩ := hs v hv'
    let c : Fin ws.length → K.Carrier := fun i => cs.get (Fin.cast hlen.symm i)
    have he : List.ofFn c = cs := by
      apply List.ext_getElem
      · simp [hlen]
      · intro i hi hj
        simp [c]
    have hcomb : linComb B ((List.ofFn c).zip ws) =
        linComb B ((List.ofFn c).zip (List.ofFn ws.get)) :=
      congrArg (fun w => linComb B ((List.ofFn c).zip w)) (List.ofFn_get ws).symm
    rw [← hc, ← he, hcomb, combo_ofFn]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  let f : Fin vs.length → S := fun i => ⟨vs.get i, hm _ (List.get_mem _ _)⟩
  have hf : LinearIndependent K.Carrier f := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have hc' := congrArg (fun x : S => (x : B.Carrier)) hc
    change (↑(∑ j, c j • f j) : B.Carrier) = B.zero at hc'
    rw [Submodule.coe_sum] at hc'
    have hsum : (∑ j, c j • vs.get j) = B.zero := hc'
    have hcomb : linComb B ((List.ofFn c).zip vs) = B.zero := by
      calc
        _ = linComb B ((List.ofFn c).zip (List.ofFn vs.get)) := congrArg (fun w => linComb B ((List.ofFn c).zip w)) (List.ofFn_get vs).symm
        _ = _ := (combo_ofFn B c vs.get).trans hsum
    exact hv (List.ofFn c) (by simp) hcomb (c i) (List.mem_ofFn.mpr ⟨i, rfl⟩)
  let _ : Module.Finite K.Carrier S := Module.Finite.span_of_finite _ (Set.finite_range _)
  have h1 := hf.fintype_card_le_finrank
  have h2 := finrank_range_le_card (R := K.Carrier) ws.get
  exact (by simpa using h1.trans h2)

theorem dim_bound {K : BaseField} {B : GradedAlg K} {P Q : B.Carrier → Prop}
    {n m : Nat} (h : HasDimAtLeast B P n) (h' : HasDimAtMost B Q m)
    (hpq : ∀ x, P x → Q x) : n ≤ m := by
  obtain ⟨vs, hvlen, hvP, hv⟩ := h
  obtain ⟨ws, hwlen, hw⟩ := h'
  rw [← hvlen]
  exact (list_indep_le_span B vs ws hv (fun x hx => hw x (hpq x (hvP x hx)))).trans hwlen


theorem span_iff {K : BaseField} (B : GradedAlg K) (vs : List B.Carrier) (x : B.Carrier) :
    letI := fieldOf K
    letI := groupOf B
    letI := moduleOf B
    InSpan B vs x ↔ x ∈ Submodule.span K.Carrier (Set.range vs.get) := by
  classical
  let _ := fieldOf K
  let _ := groupOf B
  let _ := moduleOf B
  rw [Submodule.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨cs, hlen, hc⟩
    let c : Fin vs.length → K.Carrier := fun i => cs.get (Fin.cast hlen.symm i)
    have he : List.ofFn c = cs := by
      apply List.ext_getElem
      · simp [hlen]
      · intro i hi hj
        simp [c]
    refine ⟨c, ?_⟩
    calc
      _ = linComb B ((List.ofFn c).zip (List.ofFn vs.get)) := (combo_ofFn B c vs.get).symm
      _ = x := by rw [he, List.ofFn_get, hc]
  · rintro ⟨c, hc⟩
    refine ⟨List.ofFn c, by simp, ?_⟩
    calc
      _ = linComb B ((List.ofFn c).zip (List.ofFn vs.get)) :=
        congrArg (fun w => linComb B ((List.ofFn c).zip w)) (List.ofFn_get vs).symm
      _ = x := (combo_ofFn B c vs.get).trans hc

theorem indep_ofFn {K : BaseField} (B : GradedAlg K) {n : Nat}
    (v : Fin n → B.Carrier) :
    letI := fieldOf K
    letI := groupOf B
    letI := moduleOf B
    LinearIndependent K.Carrier v → LinIndep B (List.ofFn v) := by
  classical
  let _ := fieldOf K
  let _ := groupOf B
  let _ := moduleOf B
  intro h cs hlen hc c hmem
  have hlen' : cs.length = n := by simpa using hlen
  let g : Fin n → K.Carrier := fun i => cs.get (Fin.cast hlen'.symm i)
  have he : List.ofFn g = cs := by
    apply List.ext_getElem
    · simp [hlen']
    · intro i hi hj
      simp [g]
  have hsum : ∑ i, g i • v i = B.zero := by
    rw [← combo_ofFn, he, hc]
  rw [← he, List.mem_ofFn] at hmem
  obtain ⟨i, rfl⟩ := hmem
  exact Fintype.linearIndependent_iff.mp h g hsum i

theorem homogeneous_indep {K : BaseField} (B : GradedAlg K) {n : Nat}
    (v : Fin n → B.Carrier) (deg : Fin n → Nat) (hd : Function.Injective deg)
    (hh : ∀ i, B.Homog (deg i) (v i)) (hne : ∀ i, v i ≠ B.zero) :
    LinIndep B (List.ofFn v) := by
  classical
  let _ := fieldOf K
  let _ := groupOf B
  let _ := moduleOf B
  apply indep_ofFn
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  let f : B.Carrier →ₗ[K.Carrier] B.Carrier :=
    { toFun := B.proj (deg i)
      map_add' := B.proj_add _
      map_smul' := B.proj_smul _ }
  have hh' := congrArg f hc
  change f (∑ j, c j • v j) = f 0 at hh'
  rw [map_sum, map_zero] at hh'
  have hterm : ∀ j : Fin n, j ≠ i → c j • f (v j) = 0 := by
    intro j hj
    have hp : f (v j) = 0 := B.proj_homog_ne _ _ _ (hh j) (fun h => hj (hd h))
    rw [hp, smul_zero]
  simp only [map_smul] at hh'
  rw [Finset.sum_eq_single i (fun j _ hj => hterm j hj) (by simp)] at hh'
  change c i • B.proj (deg i) (v i) = 0 at hh'
  rw [B.proj_homog_eq _ _ (hh i)] at hh'
  exact (smul_eq_zero.mp hh').resolve_right (hne i)

theorem algPow_map {K : BaseField} {A B : GradedAlg K}
    (φ : GradedAlgHom A B) (x : A.Carrier) (n : Nat) :
    φ.toFun (algPow A x n) = algPow B (φ.toFun x) n := by
  induction n with
  | zero => exact φ.map_one
  | succ n ih => rw [algPow, algPow, φ.map_mul, ih]

theorem algPow_add {K : BaseField} (A : GradedAlg K) (x : A.Carrier) (m n : Nat) :
    algPow A x (m+n) = A.mul (algPow A x m) (algPow A x n) := by
  induction n with
  | zero => symm; exact A.mul_one _
  | succ n ih => rw [Nat.add_succ, algPow, ih, A.mul_assoc, ← algPow]

theorem algPow_homog {K : BaseField} (A : GradedAlg K) (x : A.Carrier) (d : Nat)
    (h : A.Homog d x) (n : Nat) : A.Homog (n*d) (algPow A x n) := by
  induction n with
  | zero => simpa [algPow] using A.homog_one
  | succ n ih =>
    rw [Nat.succ_mul, algPow]
    exact A.homog_mul _ _ _ _ ih h

theorem powerList_eq {K : BaseField} (A : GradedAlg K) (x : A.Carrier) (n : Nat) :
    powerList A x n = List.ofFn (fun i : Fin n => algPow A x i) := by
  apply List.ext_getElem
  · simp [powerList]
  · intro i hi hj
    simp [powerList]

theorem powerList_length {K : BaseField} (A : GradedAlg K) (x : A.Carrier) (n : Nat) :
    (powerList A x n).length = n := by simp [powerList]

theorem pow_dim_lower {K : BaseField} {A B : GradedAlg K}
    (φ : GradedAlgHom A B) (α : A.Carrier) {deg d : Nat} (hd : deg > 0)
    (hh : A.Homog deg α) (h : HasFRIndex φ α d) :
    HasDimAtLeast B (InImg φ) d := by
  refine ⟨powerList B (φ.toFun α) d, powerList_length _ _ _, ?_, ?_⟩
  · intro v hv
    rw [powerList_eq, List.mem_ofFn] at hv
    obtain ⟨i, rfl⟩ := hv
    exact ⟨algPow A α i, algPow_map φ α i⟩
  · rw [powerList_eq]
    apply homogeneous_indep B _ (fun i => (i : Nat)*deg)
    · intro i j hij
      apply Fin.ext
      exact Nat.eq_of_mul_eq_mul_right hd hij
    · intro i
      exact algPow_homog B _ _ (φ.map_homog _ _ hh) _
    · intro i
      rw [← algPow_map]
      exact h.1 i i.isLt

theorem span_map {K : BaseField} {A B : GradedAlg K}
    (φ : GradedAlgHom A B) (cs : List K.Carrier) (vs : List A.Carrier) :
    φ.toFun (linComb A (cs.zip vs)) = linComb B (cs.zip (vs.map φ.toFun)) := by
  induction cs generalizing vs with
  | nil => exact φ.map_zero
  | cons c cs ih =>
    cases vs with
    | nil => exact φ.map_zero
    | cons v vs =>
      simp only [List.zip_cons_cons, List.map_cons, linComb, φ.map_add, φ.map_smul, ih]

theorem inSpan_map {K : BaseField} {A B : GradedAlg K}
    (φ : GradedAlgHom A B) {vs : List A.Carrier} {x : A.Carrier}
    (h : InSpan A vs x) : InSpan B (vs.map φ.toFun) (φ.toFun x) := by
  obtain ⟨cs, hlen, hc⟩ := h
  exact ⟨cs, by simpa using hlen, (span_map φ cs vs).symm.trans (congrArg φ.toFun hc)⟩

theorem map_dim_upper {K : BaseField} {A BX BY : GradedAlg K}
    (φ : GradedAlgHom A BY) (ψ : GradedAlgHom BY BX) (g : Nat)
    (h : HasDimAtMost BY (InImg φ) g) :
    HasDimAtMost BX (InImg (ψ.comp φ)) g := by
  obtain ⟨vs, hlen, hs⟩ := h
  refine ⟨vs.map ψ.toFun, by simpa using hlen, ?_⟩
  rintro _ ⟨x, rfl⟩
  exact inSpan_map ψ (hs _ ⟨x, rfl⟩)

theorem pow_zero_after {K : BaseField} (B : GradedAlg K) (x : B.Carrier)
    {d n : Nat} (h : algPow B x d = B.zero) (hn : d ≤ n) :
    algPow B x n = B.zero := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [algPow_add, h, B.zero_mul]

theorem powerList_span {K : BaseField} (B : GradedAlg K) (x : B.Carrier)
    (d n : Nat) (h : algPow B x d = B.zero) (y : B.Carrier)
    (hy : InSpan B (powerList B x n) y) : InSpan B (powerList B x d) y := by
  classical
  let _ := fieldOf K
  let _ := groupOf B
  let _ := moduleOf B
  rw [span_iff] at hy ⊢
  refine (Submodule.span_le.mpr ?_) hy
  rintro _ ⟨i, rfl⟩
  have hi : i.val < n := by simpa [powerList] using i.isLt
  have he : (powerList B x n).get i = algPow B x i.val := by
    change (powerList B x n)[i.val] = _
    simp [powerList]
  rw [he]
  by_cases hlt : i.val < d
  · apply Submodule.subset_span
    refine ⟨⟨i.val, by simpa [powerList] using hlt⟩, ?_⟩
    simp [powerList]
  · rw [pow_zero_after B x h (by omega)]
    exact Submodule.zero_mem _

theorem pow_dim_upper {K : BaseField} {A B : GradedAlg K}
    (φ : GradedAlgHom A B) (α : A.Carrier) (d : Nat)
    (hf : HasFRIndex φ α d) (hg : IsSinglyGenerated A α) :
    HasDimAtMost B (InImg φ) d := by
  refine ⟨powerList B (φ.toFun α) d, by simp [powerList], ?_⟩
  rintro y ⟨x, rfl⟩
  obtain ⟨n, hn⟩ := hg x
  have hm := inSpan_map φ hn
  have he : (powerList A α n).map φ.toFun = powerList B (φ.toFun α) n := by
    simp [powerList, List.map_map, Function.comp_def, algPow_map]
  rw [he] at hm
  exact powerList_span B _ _ _ ((algPow_map φ α d).symm.trans hf.2) _ hm

theorem replicate_pow {K : BaseField} (B : GradedAlg K) (x : B.Carrier) (d n : Nat) :
    (List.replicate n (d,x)).foldl (fun acc p => B.mul acc p.2) B.one =
      algPow B x n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ', List.foldl_append, ih]; rfl

theorem cup_bound {K : BaseField} {A B : GradedAlg K}
    (φ : GradedAlgHom A B) (α : A.Carrier) (deg d c : Nat)
    (hd : deg > 0) (hh : A.Homog deg α) (hf : HasFRIndex φ α d)
    (hc : HasCupLength B c) : d ≤ c+1 := by
  by_contra h
  apply hc.2
  refine ⟨List.replicate (c+1) (deg, φ.toFun α), by simp, ?_, ?_⟩
  · intro p hp
    have he := List.eq_of_mem_replicate hp
    subst p
    exact ⟨hd, φ.map_homog _ _ hh⟩
  · rw [replicate_pow, ← algPow_map]
    exact hf.1 _ (by omega)

theorem fr_mono {K : BaseField} {A BX BY : GradedAlg K}
    (φ : GradedAlgHom A BY) (ψ : GradedAlgHom BY BX) (α : A.Carrier)
    (dX dY : Nat) (hx : HasFRIndex (ψ.comp φ) α dX)
    (hy : HasFRIndex φ α dY) : dX ≤ dY := by
  by_contra h
  apply hx.1 dY (by omega)
  change ψ.toFun (φ.toFun (algPow A α dY)) = BX.zero
  rw [hy.2, ψ.map_zero]

theorem subadd {K : BaseField} {A B BU BV : GradedAlg K}
    (φ : GradedAlgHom A B) (rU : GradedAlgHom B BU) (rV : GradedAlgHom B BV)
    (α : A.Carrier) (dX dU dV : Nat) (h : RelativeCupAnnihilation rU rV)
    (hx : HasFRIndex φ α dX) (hu : HasFRIndex (rU.comp φ) α dU)
    (hv : HasFRIndex (rV.comp φ) α dV) : dX ≤ dU+dV := by
  by_contra h'
  apply hx.1 (dU+dV) (by omega)
  rw [algPow_add, φ.map_mul]
  exact h _ _ hu.2 hv.2


theorem dual_indep (d : Nat) (hd : d > 0) :
    LinIndep (gf2DualAlg d hd) [(true,false), (false,true)] := by
  intro cs hlen hc c hmem
  change cs.length = 2 at hlen
  rcases cs with _ | ⟨a, cs⟩
  · simp at hlen
  rcases cs with _ | ⟨b, cs⟩
  · simp at hlen
  have he : cs = [] := by simpa using hlen
  subst cs
  change Bool at a b c
  have ha : a = false ∧ b = false := by
    cases a <;> cases b <;> simp [linComb, gf2DualAlg, gf2] at hc ⊢
  obtain ⟨rfl,rfl⟩ := ha
  change c ∈ ([false,false] : List Bool) at hmem
  change c = false
  simpa using hmem

theorem dual_span (d : Nat) (hd : d > 0) (x : (gf2DualAlg d hd).Carrier) :
    InSpan (gf2DualAlg d hd) [(true,false), (false,true)] x := by
  rcases x with ⟨a,b⟩
  refine ⟨[a,b], rfl, ?_⟩
  cases a <;> cases b <;> rfl

theorem dual_dim (d : Nat) (hd : d > 0) :
    HasBettiSum (gf2DualAlg d hd) 2 := by
  constructor
  · exact ⟨[(true,false), (false,true)], rfl, fun _ _ => trivial, dual_indep d hd⟩
  · exact ⟨[(true,false), (false,true)], Nat.le_refl _, fun x _ => dual_span d hd x⟩

theorem deg0_indep : LinIndep gf2Deg0Alg [true] := by
  intro cs hlen hc c hmem
  change cs.length = 1 at hlen
  rcases cs with _ | ⟨a, cs⟩
  · simp at hlen
  have he : cs = [] := by simpa using hlen
  subst cs
  change Bool at a c
  have ha : a = false := by
    cases a <;> simp [linComb, gf2Deg0Alg, gf2] at hc ⊢
  subst a
  change c ∈ ([false] : List Bool) at hmem
  change c = false
  simpa using hmem

theorem deg0_dim : HasBettiSum gf2Deg0Alg 1 := by
  constructor
  · exact ⟨[true], rfl, fun _ _ => trivial, deg0_indep⟩
  · refine ⟨[true], by decide, ?_⟩
    intro x _
    exact ⟨[x], rfl, by cases x <;> rfl⟩

theorem proj_fr : HasFRIndex projTwoToOne (false,true,false) 1 := by
  constructor
  · intro k hk
    have he : k = 0 := by omega
    subst k
    change (true,false) ≠ (false,false)
    decide
  · rfl

theorem proj_dim : HasGiventalIndex projTwoToOne 2 := by
  constructor
  · refine ⟨[(true,false), (false,true)], rfl, ?_, dual_indep 2 (by decide)⟩
    intro x hx
    rcases x with ⟨a,b⟩
    exact ⟨(a,false,b), rfl⟩
  · exact (dual_dim 2 (by decide)).2.imp fun vs ⟨hlen, hs⟩ => ⟨hlen, fun x _ => hs x trivial⟩

theorem incl_dim : HasGiventalIndex inclDiskToCircle 1 := by
  constructor
  · refine ⟨[(true,false)], rfl, ?_, ?_⟩
    · intro x hx
      change x ∈ ([(true,false)] : List (Bool × Bool)) at hx
      have he : x = (true,false) := List.mem_singleton.mp hx
      subst x
      exact ⟨true, rfl⟩
    · intro cs hlen hc c hmem
      change cs.length = 1 at hlen
      rcases cs with _ | ⟨a, cs⟩
      · simp at hlen
      have he : cs = [] := by simpa using hlen
      subst cs
      change Bool at a c
      have ha : a = false := by
        cases a <;> simp [linComb, gf2DualAlg, gf2] at hc ⊢
      subst a
      change c ∈ ([false] : List Bool) at hmem
      change c = false
      simpa using hmem
  · refine ⟨[(true,false)], by decide, ?_⟩
    rintro x ⟨c, rfl⟩
    exact ⟨[c], rfl, by cases c <;> rfl⟩

theorem pos_dual (d : Nat) (hd : d > 0) (n : Nat) (x : (gf2DualAlg d hd).Carrier)
    (hn : n > 0) (hh : (gf2DualAlg d hd).Homog n x) : x.1 = false := by
  change (n = 0 ∧ x.2 = false) ∨ (n = d ∧ x.1 = false) ∨ x = (false,false) at hh
  rcases hh with ⟨he, _⟩ | ⟨_, he⟩ | he
  · omega
  · exact he
  · rw [he]

theorem dual_cup : HasCupLength (gf2DualAlg 1 (by decide)) 1 := by
  constructor
  · refine ⟨[(1, (false,true))], rfl, ?_, ?_⟩
    · intro p hp
      change p ∈ ([(1, (false,true))] : List (Nat × (Bool × Bool))) at hp
      have he : p = (1, (false,true)) := List.mem_singleton.mp hp
      subst p
      exact ⟨by decide, Or.inr (Or.inl ⟨rfl,rfl⟩)⟩
    · change (false,true) ≠ (false,false)
      decide
  · rintro ⟨xs, hlen, hh, hne⟩
    rcases xs with _ | ⟨p, xs⟩
    · simp at hlen
    rcases xs with _ | ⟨q, xs⟩
    · simp at hlen
    have he : xs = [] := by simpa using hlen
    subst xs
    have hp := hh p (by simp)
    have hq := hh q (by simp)
    have hp0 := pos_dual 1 (by decide) p.1 p.2 hp.1 hp.2
    have hq0 := pos_dual 1 (by decide) q.1 q.2 hq.1 hq.2
    apply hne
    change (gf2DualAlg 1 (by decide)).mul
        ((gf2DualAlg 1 (by decide)).mul (gf2DualAlg 1 (by decide)).one p.2) q.2 = _
    rw [(gf2DualAlg 1 (by decide)).one_mul]
    rcases p with ⟨dp,a,b⟩
    rcases q with ⟨dq,c,e⟩
    change a = false at hp0
    change c = false at hq0
    subst a; subst c
    cases b <;> cases e <;> rfl

theorem deg0_cup : HasCupLength gf2Deg0Alg 0 := by
  constructor
  · refine ⟨[], rfl, by simp, by change true ≠ false; decide⟩
  · rintro ⟨xs, hlen, hh, hne⟩
    rcases xs with _ | ⟨p, xs⟩
    · simp at hlen
    have he : xs = [] := by simpa using hlen
    subst xs
    have hp := hh p (by simp)
    have hp' : p.1 = 0 ∨ p.2 = false := hp.2
    have hzero : p.2 = false := hp'.resolve_left (Nat.ne_of_gt hp.1)
    apply hne
    change gf2Deg0Alg.mul gf2Deg0Alg.one p.2 = gf2Deg0Alg.zero
    rw [gf2Deg0Alg.one_mul, hzero]
    rfl

end OMA.Aux_mo_321179

open OMA.S_mo_321179 OMA.Aux_mo_321179 in
theorem OMA.solution : type_of% @OMA.S_mo_321179.main := by
  refine ⟨?_, ?_, ?_, ⟨proj_fr, proj_dim⟩, ⟨incl_dim, dual_cup, deg0_cup, dual_dim 1 (by decide), deg0_dim⟩⟩
  · intro K A B φ α deg d g c b hd hh hf
    have hl := pow_dim_lower φ α hd hh hf
    refine ⟨?_, ?_, cup_bound φ α deg d c hd hh hf, ?_⟩
    · intro h
      exact dim_bound hl h.2 (fun _ h => h)
    · intro h hb
      exact dim_bound h.1 hb.2 (fun _ _ => trivial)
    · intro hs
      exact ⟨hl, pow_dim_upper φ α d hf hs⟩
  · intro K A BX BY φ ψ α dx dy gx gy
    refine ⟨fr_mono φ ψ α dx dy, ?_⟩
    intro hx hy
    exact dim_bound hx.1 (map_dim_upper φ ψ gy hy.2) (fun _ h => h)
  · intro K A B BU BV φ rU rV α dx du dv h hx hu hv
    have hb := subadd φ rU rV α dx du dv h hx hu hv
    exact ⟨hb, by omega⟩
