import OMAStatements.S_mo_315537

open OMA.S_mo_315537
open Letter Module
open scoped TensorProduct DirectSum

namespace OMA.P_mo_315537

lemma laws : algebraLaws := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p q r
    funext i
    cases i with
    | none => simp [mulCoordinate, mul_assoc]
    | some a => cases a <;> simp [mulCoordinate] <;> ring
  · intro p
    constructor <;> funext i <;> cases i with
    | none => simp [mulCoordinate, unitCoordinate]
    | some a => cases a <;> simp [mulCoordinate, unitCoordinate]
  · intro p q
    funext i
    cases i with
    | none => simp [mulCoordinate, diffCoordinate]
    | some a => cases a <;> simp [mulCoordinate, diffCoordinate, Pi.add_apply] <;> ring
  · intro p
    funext i
    simp [diffCoordinate]
  · intros; rfl
  · intros; rfl
  · intro a b
    funext i
    rcases a with _ | a <;> rcases b with _ | b <;> rcases i with _ | i
    all_goals repeat' (first | cases a | cases b | cases i)
    all_goals simp [mulCoordinate, coeffMult, mult, emit, Finsupp.single_apply]
  · intro a
    funext i
    rcases a with _ | a <;> rcases i with _ | i
    all_goals repeat' (first | cases a | cases i)
    all_goals simp [diffCoordinate, coeffDiff, diff, emit, Finsupp.single_apply]
  · intro a b c h
    rcases a with _ | a <;> rcases b with _ | b
    all_goals repeat' (first | cases a | cases b)
    all_goals simp [coeffMult, mult] at h
    all_goals subst c
    all_goals simp [degreeCoeff, degreeLetter]
  · intro a b h
    rcases a with _ | a
    all_goals try cases a
    all_goals simp [coeffDiff, diff] at h
    all_goals subst b
    all_goals decide
  · intro u v c h
    rcases u with _ | ⟨a, _ | ⟨b,u⟩⟩ <;>
      rcases v with _ | ⟨d, _ | ⟨f,v⟩⟩
    all_goals simp [e] at h
    all_goals repeat' (first | cases a | cases d)
    all_goals try simp [merge] at h
    all_goals subst c
    all_goals decide

lemma splits_spec (u : Word) : splits u = (List.range (u.length+1)).map (fun i => (u.take i, u.drop i)) := by
  induction u with
  | nil => rfl
  | cons a u ih =>
    simp [splits, ih, List.range_succ_eq_map, List.map_map, Function.comp_def]

lemma splits_len (u p q : Word) (hm : (p,q) ∈ splits u) : p.length + q.length = u.length := by
  rw [splits_spec] at hm
  obtain ⟨i, hi, he⟩ := List.mem_map.mp hm
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
  simp
  omega

lemma e_bound (u v : Word) (h : 2 < u.length + v.length) : e u v = none := by
  rcases u with _ | ⟨a, _ | ⟨b,u⟩⟩ <;>
    rcases v with _ | ⟨c, _ | ⟨d,v⟩⟩ <;>
    simp_all [e]

lemma mult_bound (u v r s : Word) (h : 2 < u.length + v.length + r.length + s.length) :
    (e u v).bind (fun a => (e r s).bind (mult a)) = none := by
  have he (p q : Word) (a : Letter) (ha : e p q = some a) (hne : a = x ∨ a = y) :
      p.length + q.length = 1 := by
    rcases hne with rfl | rfl <;> cases p <;> cases q <;> simp_all [e]
    all_goals repeat' (first | split at ha | contradiction | simp_all [merge] | omega)
  cases hu : e u v with
  | none => rfl
  | some a =>
    cases hr : e r s with
    | none => rfl
    | some b =>
      cases a <;> cases b <;> simp [mult]
      have h1 := he u v x hu (Or.inl rfl)
      have h2 := he r s y hr (Or.inr rfl)
      omega

lemma internal_len (u t : Word) (hm : t ∈ internal u) : t.length = u.length := by
  induction u generalizing t with
  | nil => simp [internal] at hm
  | cons a u ih =>
    simp only [internal, List.mem_append, List.mem_map] at hm
    rcases hm with ⟨b, _, rfl⟩ | ⟨s, hs, rfl⟩
    · rfl
    · simp [ih s hs]

lemma adjacent_len (u t : Word) (hm : t ∈ adjacent u) : t.length + 1 = u.length := by
  induction u generalizing t with
  | nil => simp [adjacent] at hm
  | cons a u ih =>
    cases u with
    | nil => simp [adjacent] at hm
    | cons b u =>
      simp only [adjacent, List.mem_append, List.mem_map] at hm
      rcases hm with ⟨c, _, rfl⟩ | ⟨s, hs, rfl⟩
      · rfl
      · simp at ih ⊢
        have := ih s hs
        omega

lemma total_zero {A : Type} [DecidableEq A] (l : List (Option A)) (h : ∀ a ∈ l, a = none) :
    total l = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have hh := ih (fun b hb => h b (by simp [hb]))
    simp only [total] at hh
    simp [total, h a (by simp), emit, hh]

lemma curv_large (u v : Word) (h : 3 < u.length + v.length) : curvature u v = 0 := by
  unfold curvature
  rw [e_bound u v (by omega)]
  have hb (p q : Word) (hp : 3 < p.length + q.length) :
      total ((barD p).map (e · q)) = 0 := by
    apply total_zero
    intro a ha
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp ha
    apply e_bound
    simp only [barD, List.mem_append] at ht
    rcases ht with ht | ht
    · have := internal_len p t ht; omega
    · have := adjacent_len p t ht; omega
  rw [hb u v h]
  have hv : total ((barD v).map (e u)) = 0 := by
    apply total_zero
    intro a ha
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp ha
    apply e_bound
    simp only [barD, List.mem_append] at ht
    rcases ht with ht | ht
    · have := internal_len v t ht; omega
    · have := adjacent_len v t ht; omega
  rw [hv]
  simp only [emit, Option.bind_none, Option.elim_none, zero_add, add_zero]
  apply total_zero
  intro a ha
  obtain ⟨⟨⟨p,q⟩,⟨r,s⟩⟩, hs, rfl⟩ := List.mem_map.mp ha
  simp only [cutPairs, List.mem_flatMap, List.mem_map] at hs
  obtain ⟨⟨p',r'⟩, hp, ⟨⟨q',s'⟩, hq, he⟩⟩ := hs
  cases he
  have h1 := splits_len u p' r' hp
  have h2 := splits_len v q' s' hq
  exact mult_bound p' q' r' s' (by omega)

set_option maxHeartbeats 4000000 in
lemma curv (u v : Word) : curvature u v = 0 := by
  by_cases h : 3 < u.length + v.length
  · exact curv_large u v h
  · have hz : (1 : K) + 1 = 0 := by decide
    have hz' (a : V) : a + a = 0 := by ext; simp [← two_mul, show (2 : K) = 0 by decide]
    rcases u with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d,u⟩⟩⟩⟩ <;>
      rcases v with _ | ⟨f, _ | ⟨g, _ | ⟨j, _ | ⟨k,v⟩⟩⟩⟩
    all_goals simp_all only [List.length_cons, List.length_nil]
    all_goals try omega
    all_goals repeat' (first | cases a | cases b | cases c | cases f | cases g | cases j)
    all_goals simp [curvature, emit, total, barD, internal, adjacent, cutPairs, splits, e, diff, mult, merge, optList, hz']

lemma assoc_nonempty (a b : Letter) (u v w : Word) (hw : w ≠ []) :
    total ((quasiShuffle (a :: u) (b :: v)).map (e · w)) = 0 ∧
    total ((quasiShuffle (a :: u) (b :: v)).map (e w)) = 0 := by
  have hn (p q : Word) (hp : p ≠ [] ∨ q ≠ []) : [] ∉ quasiShuffle p q := by
    cases p <;> cases q <;> simp_all [quasiShuffle]
  have he (t : Word) (ht : t ∈ quasiShuffle (a :: u) (b :: v)) :
      e t w = none ∧ e w t = none := by
    simp only [quasiShuffle, List.mem_append, List.mem_map, List.mem_flatMap] at ht
    rcases ht with (⟨q,hq,rfl⟩ | ⟨q,hq,rfl⟩) | ⟨c,hc,q,hq,rfl⟩
    · cases q with
      | nil => exact (hn u (b :: v) (Or.inr (by simp)) hq).elim
      | cons d q => cases w <;> simp_all [e]
    · cases q with
      | nil => exact (hn (a :: u) v (Or.inl (by simp)) hq).elim
      | cons d q => cases w <;> simp_all [e]
    · have hc' : c = Letter.h := by cases a <;> cases b <;> simp_all [merge, optList]
      subst c
      cases q <;> cases w <;> simp_all [e]
      all_goals rename_i d w; cases w <;> simp_all [e]
      all_goals cases d <;> simp [merge]
  constructor <;> apply total_zero <;> intro t ht <;>
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp ht
  · exact (he q hq).1
  · exact (he q hq).2

lemma e_nil (u : Word) : e [] u = e u [] := by
  cases u with
  | nil => rfl
  | cons a u => cases u <;> rfl

lemma proj (u v : Word) : total ((quasiShuffle u v).map (e · [])) = emit (e u v) := by
  have hn (p q : Word) (hp : p ≠ [] ∨ q ≠ []) : [] ∉ quasiShuffle p q := by
    cases p <;> cases q <;> simp_all [quasiShuffle]
  have hz (a : Letter) (p q : Word) (hp : p ≠ [] ∨ q ≠ []) :
      total (((quasiShuffle p q).map (a :: ·)).map (e · [])) = 0 := by
    apply total_zero
    intro o ho
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp ho
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ht
    cases s with
    | nil => exact (hn p q hp hs).elim
    | cons b s => rfl
  cases u with
  | nil => simp [quasiShuffle, total, e_nil]
  | cons a u =>
    cases v with
    | nil => simp [quasiShuffle, total]
    | cons b v =>
      rw [quasiShuffle]
      have h1 := hz a u (b :: v) (Or.inr (by simp))
      have h2 := hz b (a :: u) v (Or.inl (by simp))
      simp only [List.map_append, show ∀ (l m : List (Option Letter)), total (l ++ m) = total l + total m from
        fun l m => by simp [total], h1, h2, zero_add]
      by_cases h : u = [] ∧ v = []
      · obtain ⟨rfl,rfl⟩ := h
        cases a <;> cases b <;> simp [quasiShuffle, e, merge, optList, emit,total]
      · have hp : u ≠ [] ∨ v ≠ [] := by tauto
        have hr : e (a :: u) (b :: v) = none := by
          cases u <;> cases v <;> simp_all [e]
        rw [hr]
        apply total_zero
        intro o ho
        obtain ⟨t, ht, rfl⟩ := List.mem_map.mp ho
        obtain ⟨c, hc, ht⟩ := List.mem_flatMap.mp ht
        obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ht
        cases s with
        | nil => exact (hn u v hp hs).elim
        | cons d s => rfl

lemma assoc (u v w : Word) : assocLeft u v w = assocRight u v w := by
  unfold assocLeft assocRight
  cases u with
  | nil => simp only [quasiShuffle, List.map_cons, List.map_nil, total, List.sum_cons, List.sum_nil, add_zero, List.map_map, Function.comp_def]
           simpa only [total, List.map_map, Function.comp_def, e_nil] using (proj v w).symm
  | cons a u =>
    cases v with
    | nil => simp [quasiShuffle, total]
    | cons b v =>
      cases w with
      | nil => simpa [quasiShuffle, total] using proj (a :: u) (b :: v)
      | cons c w =>
        exact ((assoc_nonempty a b u v (c :: w) (by simp)).1).trans
          ((assoc_nonempty b c v w (a :: u) (by simp)).2).symm

noncomputable def wb : Basis Word K TensorBar :=
  (DFinsupp.basis fun n : ℕ => Basis.piTensorProduct (fun _ : Fin n => (Finsupp.basisSingleOne : Basis Letter K V))).reindex List.equivSigmaTuple.symm

lemma wb_apply (u : Word) : wb u = wordTensor u := by
  classical
  rw [wb, Basis.reindex_apply]
  change (DFinsupp.basis _ : Basis (Σ n : ℕ, Fin n → Letter) K TensorBar) ⟨u.length, u.get⟩ = _
  apply (DFinsupp.basis (fun n : ℕ => Basis.piTensorProduct (fun _ : Fin n => (Finsupp.basisSingleOne : Basis Letter K V)))).repr.injective
  rw [Basis.repr_self]
  change Finsupp.single ⟨u.length,u.get⟩ 1 = (sigmaFinsuppLequivDFinsupp K).symm
    (DFinsupp.mapRange.linearEquiv (fun n : ℕ => (Basis.piTensorProduct (fun _ : Fin n => (Finsupp.basisSingleOne : Basis Letter K V))).repr)
      (wordTensor u))
  apply (sigmaFinsuppLequivDFinsupp K).injective
  rw [LinearEquiv.apply_symm_apply]
  change sigmaFinsuppEquivDFinsupp _ = DFinsupp.mapRange _ (fun i => map_zero _) _
  rw [sigmaFinsuppEquivDFinsupp_single]
  change _ = DFinsupp.mapRange _ (fun i => map_zero _) (DFinsupp.single (β := TensorPower) u.length
    (PiTensorProduct.tprod K fun i : Fin u.length => Finsupp.single (u.get i) (1 : K)))
  rw [DFinsupp.mapRange_single]
  congr 1
  have hb := Basis.piTensorProduct_apply (fun _ : Fin u.length => (Finsupp.basisSingleOne : Basis Letter K V)) u.get
  simp only [Finsupp.coe_basisSingleOne] at hb
  rw [← hb, Basis.repr_self]

set_option maxHeartbeats 4000000 in
lemma square : (let witness : Term →₀ K := Finsupp.single (none, [x], [y]) 1
     printed (printed witness) = Finsupp.single (some z, [], []) 1 ∧
     printed (printed witness) ≠ 0 ∧ corrected (corrected witness) = 0) := by
  let X : Term →₀ K := Finsupp.single (some x, [], [y]) 1
  let Y : Term →₀ K := Finsupp.single (some y, [x], []) 1
  let H : Term →₀ K := Finsupp.single (some h, [], []) 1
  let Z : Term →₀ K := Finsupp.single (some z, [], []) 1
  let W : Term →₀ K := Finsupp.single (none, [x], [y]) 1
  have hp : printed W = X + Y := by
    simp [printed, operator, W, X, Y, Finsupp.linearCombination_single, total, emit, printedTerms, optList, coeffDiff, coeffMult, barD, internal, adjacent, diff]
  have px : printed X = Z := by
    simp [printed, operator, X, Z, Finsupp.linearCombination_single, total, emit, printedTerms, optList, coeffDiff, coeffMult, mult, barD, internal, adjacent, diff]
  have py : printed Y = 0 := by
    simp [printed, operator, Y, Finsupp.linearCombination_single, total, emit, printedTerms, optList, coeffDiff, coeffMult, mult, barD, internal, adjacent, diff]
  have hc : corrected W = X + Y + H := by
    simp [corrected, operator, W, X, Y, H, Finsupp.linearCombination_single, total, emit, printedTerms, mixedTerms, optList, coeffDiff, coeffMult, barD, internal, adjacent, diff, cutPairs, splits, e, merge, add_assoc]
  have cx : corrected X = Z := by
    simp [corrected, operator, X, Z, Finsupp.linearCombination_single, total, emit, printedTerms, mixedTerms, optList, coeffDiff, coeffMult, mult, barD, internal, adjacent, diff, cutPairs, splits]
  have cy : corrected Y = 0 := by
    simp [corrected, operator, Y, Finsupp.linearCombination_single, total, emit, printedTerms, mixedTerms, optList, coeffDiff, coeffMult, mult, barD, internal, adjacent, diff, cutPairs, splits]
  have ch : corrected H = Z := by
    simp [corrected, operator, H, Z, Finsupp.linearCombination_single, total, emit, printedTerms, mixedTerms, optList, coeffDiff, coeffMult, mult, barD, internal, adjacent, diff, cutPairs, splits]
  have hz : Z + Z = 0 := by ext; simp [← two_mul, show (2 : K) = 0 by decide]
  change printed (printed W) = Z ∧ printed (printed W) ≠ 0 ∧ corrected (corrected W) = 0
  rw [hp, hc, map_add, px, py, add_zero, map_add, map_add, cx, cy, ch, add_zero, hz]
  simp [Z]

end OMA.P_mo_315537

open OMA.P_mo_315537

theorem OMA.solution : type_of% @OMA.S_mo_315537.main := by
  refine ⟨laws, curv, assoc, splits_spec, ⟨Finsupp.linearEquivFunOnFinite K K Coeff, fun _ _ => rfl⟩,
    ⟨wb.repr, fun u => by rw [← wb_apply, Basis.repr_self]⟩, ?_, square⟩
  let b := (Finsupp.basisSingleOne : Basis Coeff K (Coeff →₀ K)).tensorProduct (wb.tensorProduct wb)
  refine ⟨b.repr, fun a u v => ?_⟩
  rw [← Basis.repr_self b (a,u,v)]
  congr 1
  simp [b, termTensor, wb_apply, wordTensor, Basis.tensorProduct_apply, Finsupp.coe_basisSingleOne]
