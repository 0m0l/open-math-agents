import OMAStatements.S_mo_262829

namespace OMA.P_mo_262829

open OMA.S_mo_262829 Polynomial Finset

private lemma collision {A B : Type*} (f : A →₀ ℤ) (r : A → B) (h : f.mapDomain r = 0)
    {a : A} (ha : a ∈ f.support) : ∃ b ∈ f.support, b ≠ a ∧ r b = r a := by
  classical
  by_contra! hn
  have hv := DFunLike.congr_fun h (r a)
  rw [Finsupp.mapDomain, Finsupp.sum_apply, Finsupp.sum, Finset.sum_eq_single a] at hv
  · exact (Finsupp.mem_support_iff.mp ha) (by simpa using hv)
  · intro b hb hba
    exact Finsupp.single_eq_of_ne' (hn b hb hba)
  · exact fun hna => False.elim (hna ha)

private lemma y_degree {K : Type*} [Field K] {d : ℕ} {Q : Biv K} (h : DegreeAtMost d Q) :
    Q.natDegree ≤ d := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  ext i
  by_contra! hn
  have hi := h i j (by simpa using hn)
  omega

private lemma affine_injective {K : Type*} [Field K] :
    Function.Injective (fun t : K × K => C t.1 * X + C t.2) := by
  rintro ⟨a,b⟩ ⟨c,d⟩ h
  have h₁ := congrArg (fun P : Polynomial K => P.coeff 1) h
  have h₀ := congrArg (fun P : Polynomial K => P.coeff 0) h
  simpa [coeff_add, coeff_C_mul, coeff_X, coeff_C] using And.intro h₁ h₀

private lemma lower {K : Type*} [Field K] [Fintype K] {d : ℕ} {f : Biv K →₀ ℤ}
    (hf : f ≠ 0) (hd : ∀ Q ∈ f.support, DegreeAtMost d Q) (hb : Balanced f) :
    (Fintype.card K)^2 ≤ d * (f.support.card - 1) := by
  classical
  obtain ⟨P,hP⟩ := Finsupp.support_nonempty_iff.mpr hf
  let A := f.support.erase P
  let lines (Q : Biv K) := univ.filter fun t : K × K => slope t.1 t.2 Q = slope t.1 t.2 P
  have hcov : univ ⊆ A.biUnion lines := by
    intro t _
    obtain ⟨Q,hQ,hne,he⟩ := collision f (slope t.1 t.2) (hb.1 ..) hP
    exact mem_biUnion.mpr ⟨Q,mem_erase.mpr ⟨hne,hQ⟩,mem_filter.mpr ⟨mem_univ _,he⟩⟩
  have hcard (Q : Biv K) (hQ : Q ∈ A) : (lines Q).card ≤ d := by
    obtain ⟨hne,hm⟩ := mem_erase.mp hQ
    let e : K × K ↪ Polynomial K := ⟨_,affine_injective⟩
    have hr : ((lines Q).map e).val ⊆ (Q-P).roots := by
      intro z hz
      obtain ⟨t, ht, rfl⟩ := mem_map.mp hz
      apply (Polynomial.mem_roots (sub_ne_zero.mpr hne)).mpr
      change (Q-P).eval (C t.1 * X + C t.2) = 0
      rw [eval_sub, sub_eq_zero]
      exact (mem_filter.mp ht).2
    have hn := card_le_degree_of_subset_roots hr
    rw [card_map] at hn
    exact hn.trans (natDegree_sub_le _ _ |>.trans (max_le (y_degree (hd Q hm)) (y_degree (hd P hP))))
  calc
    (Fintype.card K)^2 = (univ : Finset (K×K)).card := by simp [sq]
    _ ≤ (A.biUnion lines).card := card_le_card hcov
    _ ≤ ∑ Q ∈ A, (lines Q).card := card_biUnion_le
    _ ≤ ∑ _Q ∈ A, d := sum_le_sum hcard
    _ = d * (f.support.card - 1) := by simp [A, card_erase_of_mem hP, Nat.mul_comm]

private def tag {D : Type*} [AddCommGroup D] (v w : D) (i j : Bool) : D :=
  (if i then v else 0) + (if j then w else 0)

private def sign (i j : Bool) : ℤ := if i = j then 1 else -1

private noncomputable def weights {E D : Type*} [Fintype E] [AddCommGroup D]
    (U : E → D) (v w : D) : D →₀ ℤ :=
  ∑ t : Bool × Bool × E, Finsupp.single (tag v w t.1 t.2.1 + U t.2.2) (sign t.1 t.2.1)

private lemma cube_value {E D : Type*} [Fintype E] [AddCommGroup D]
    (U : E → D) (v w : D)
    (h : Function.Injective (fun t : Bool × Bool × E => tag v w t.1 t.2.1 + U t.2.2))
    (t : Bool × Bool × E) :
    weights U v w (tag v w t.1 t.2.1 + U t.2.2) = sign t.1 t.2.1 := by
  classical
  unfold weights
  rw [Finsupp.finsetSum_apply, Finset.sum_eq_single t]
  · exact Finsupp.single_eq_same
  · intro b _ hb
    exact Finsupp.single_eq_of_ne' (h.ne hb)
  · simp

private lemma cube_support {E D : Type*} [Fintype E] [AddCommGroup D]
    (U : E → D) (v w : D) {x : D} (hx : x ∈ (weights U v w).support) :
    ∃ t : Bool × Bool × E, tag v w t.1 t.2.1 + U t.2.2 = x := by
  classical
  by_contra! hn
  apply Finsupp.mem_support_iff.mp hx
  unfold weights
  rw [Finsupp.finsetSum_apply]
  exact Finset.sum_eq_zero fun t _ => Finsupp.single_eq_of_ne' (hn t)

private lemma cube_cancel {E D B : Type*} [Fintype E] [AddCommGroup E] [AddCommGroup D]
    [AddCommGroup B] (U : E →+ D) (v w : D) (r : D →+ B)
    (hr : (∃ t, r v = r (U t)) ∨ (∃ t, r w = r (U t))) :
    Finsupp.mapDomain r (weights U v w) = 0 := by
  classical
  let F (z : B) : B →₀ ℤ := ∑ t : E, Finsupp.single (z + r (U t)) 1
  have slide (z : B) (t : E) : F (z + r (U t)) = F z := by
    simpa only [F, Equiv.coe_addLeft, map_add, add_assoc] using
      Equiv.sum_comp (Equiv.addLeft t) (fun t' : E => Finsupp.single (z+r (U t')) (1:ℤ))
  have compute : Finsupp.mapDomain r (weights U v w) =
      F (r v + r w) - F (r v) - F (r w) + F 0 := by
    unfold weights
    rw [Finsupp.mapDomain_finsetSum]
    simp only [Finsupp.mapDomain_single, Fintype.sum_prod_type, Fintype.sum_bool, tag, sign,
      Bool.true_eq_false, Bool.false_eq_true, ↓reduceIte, F, map_add, map_zero, add_zero, zero_add,
      Finsupp.single_neg, Finset.sum_neg_distrib]
    abel
  rw [compute]
  rcases hr with ⟨a,ha⟩ | ⟨a,ha⟩
  · rw [add_comm (r v), ha, slide, ← zero_add (r (U a)), slide]
    abel
  · rw [ha, slide, ← zero_add (r (U a)), slide]
    abel

private noncomputable def diff (k : Type*) [Field k] [Fintype k]
    {R : Type*} [CommRing R] [Algebra k R] : R →+ R :=
  (FiniteField.frobeniusAlgHom k R).toRingHom.toAddMonoidHom - AddMonoidHom.id R

private lemma diff_apply (k : Type*) [Field k] [Fintype k]
    {R : Type*} [CommRing R] [Algebra k R] (x : R) :
    diff k x = x ^ Fintype.card k - x := rfl

private lemma range_card (k K : Type*) [Field k] [Fintype k] [Field K] [Fintype K] [Algebra k K] :
    Fintype.card k * Nat.card (diff k (R := K)).range ≤ Fintype.card K := by
  let D := diff k (R := K)
  let emb (a : k) : D.ker := ⟨algebraMap k K a, by
    change (algebraMap k K a)^Fintype.card k - algebraMap k K a = 0
    rw [← map_pow, FiniteField.pow_card, sub_self]⟩
  have hi : Function.Injective emb := fun a b h =>
    (algebraMap k K).injective (congrArg Subtype.val h)
  have h := Nat.card_le_card_of_injective emb hi
  have he := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup D.ker
  rw [Nat.card_congr (QuotientAddGroup.quotientKerEquivRange D).toEquiv] at he
  rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, he, Nat.mul_comm (Nat.card D.range)]
  exact Nat.mul_le_mul_right _ h

section Examples

variable (k K : Type*) [Field k] [Fintype k] [Field K] [Algebra k K]

private abbrev Params := K × (diff k (R := K)).range

private noncomputable def base : Params k K →+ Biv K where
  toFun t := C (diff k (C t.1 * X : Polynomial K) + C t.2.val)
  map_zero' := by simp
  map_add' t u := by
    simp [add_mul, map_add, add_add_add_comm]

private noncomputable def yShift : Biv K := X ^ Fintype.card k - X

private noncomputable def xShift : Biv K := C (X ^ (2 * Fintype.card k) - X^2)

private noncomputable def encode (t : Bool × Bool × Params k K) : Biv K :=
  tag (yShift k K) (xShift k K) t.1 t.2.1 + base k K t.2.2

private lemma encode_injective : Function.Injective (encode k K) := by
  let m := Fintype.card k
  have hm : 1 < m := Fintype.one_lt_card
  have hm₀ : m ≠ 0 := by omega
  have hm₁ : m ≠ 1 := by omega
  have h₂m₁ : 2*m ≠ 1 := by omega
  have h₂m₂ : 2*m ≠ 2 := by omega
  have h₂mm : 2*m ≠ m := by omega
  have h₂m₀ : 2*m ≠ 0 := by omega
  have readout (i j : Bool) (a : K) (b : (diff k (R := K)).range) :
      let P := encode k K (i,j,a,b)
      ((P.coeff m).coeff 0, (P.coeff 0).coeff (2*m), (P.coeff 0).coeff 1, (P.coeff 0).coeff 0) =
      ((if i then 1 else 0 : K), (if j then 1 else 0 : K), -a, (b : K)) := by
    cases i <;> cases j <;>
      simp [encode, tag, yShift, xShift, base, diff_apply, mul_pow, ← map_pow,
        coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C, ← show m = Fintype.card k from rfl,
        hm₀, hm₀.symm, hm₁.symm, h₂m₁.symm, h₂m₂, h₂mm, h₂m₀, h₂m₀.symm]
  rintro ⟨i,j,a,b⟩ ⟨i',j',a',b'⟩ h
  have h' := congrArg (fun P : Biv K =>
    ((P.coeff m).coeff 0, (P.coeff 0).coeff (2*m), (P.coeff 0).coeff 1, (P.coeff 0).coeff 0)) h
  rw [readout, readout] at h'
  cases i <;> cases i' <;> cases j <;> cases j' <;> simp_all

private lemma encode_degree (t : Bool × Bool × Params k K) :
    DegreeAtMost (2*Fintype.card k) (encode k K t) := by
  rcases t with ⟨e,h,a,b⟩
  intro i j hn
  by_contra! hc
  apply hn
  have hm : 1 < Fintype.card k := Fintype.one_lt_card
  cases e <;> cases h <;>
    simp [encode, tag, yShift, xShift, base, diff_apply, mul_pow, ← map_pow,
      coeff_add, coeff_sub, coeff_X_pow, coeff_X, coeff_C] <;>
    split_ifs <;> simp_all [coeff_one, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C] <;>
    (try split_ifs) <;> (try omega) <;> (try simp_all)
  all_goals rw [← map_pow C, coeff_C_mul, coeff_X_pow]; split_ifs <;> simp_all <;> try omega

private lemma slope_shift (a b : K) :
    ∃ t : Params k K, slope a b (yShift k K) = slope a b (base k K t) := by
  refine ⟨(a, ⟨diff k b, b, rfl⟩), ?_⟩
  have h := (diff k (R := Polynomial K)).map_add (C a * X) (C b)
  simpa [OMA.S_mo_262829.slope, yShift, base, diff_apply] using h

private lemma vertical_shift (b : K) :
    ∃ t : Params k K, vertical b (xShift k K) = vertical b (base k K t) := by
  refine ⟨(0, ⟨diff k (b^2), b^2, rfl⟩), ?_⟩
  simp [vertical, xShift, base, diff_apply, pow_mul]

private lemma upper [Fintype K] :
    ∃ f : Biv K →₀ ℤ, f ≠ 0 ∧ Balanced f ∧
      (∀ Q ∈ f.support, DegreeAtMost (2 * Fintype.card k) Q) ∧
      (∀ Q, f Q = 0 ∨ f Q = 1 ∨ f Q = -1) ∧
      Fintype.card k * f.support.card ≤ 4 * (Fintype.card K)^2 := by
  classical
  let _ := Fintype.ofFinite (diff k (R := K)).range
  let f := weights (base k K) (yShift k K) (xShift k K)
  have val (t : Bool × Bool × Params k K) : f (encode k K t) = sign t.1 t.2.1 :=
    cube_value _ _ _ (encode_injective k K) t
  have hs {Q : Biv K} (hQ : Q ∈ f.support) : ∃ t, encode k K t = Q :=
    cube_support _ _ _ hQ
  refine ⟨f, ?_, ⟨?_,?_⟩, ?_, ?_, ?_⟩
  · intro h
    have hv := val (false,false,0)
    simp [h,sign] at hv
  · intro a b
    exact cube_cancel _ _ _ (slope a b).toAddMonoidHom (Or.inl (slope_shift k K a b))
  · intro b
    exact cube_cancel _ _ _ (vertical b).toAddMonoidHom (Or.inr (vertical_shift k K b))
  · intro Q hQ
    obtain ⟨t,rfl⟩ := hs hQ
    exact encode_degree k K t
  · intro Q
    by_cases h : f Q = 0
    · exact Or.inl h
    obtain ⟨t,rfl⟩ := hs (Finsupp.mem_support_iff.mpr h)
    rw [val, sign]
    split <;> simp
  · have him : f.support ⊆ univ.image (encode k K) := by
      intro Q hQ
      obtain ⟨t,rfl⟩ := hs hQ
      exact mem_image.mpr ⟨t,mem_univ _,rfl⟩
    have hcard := (Finset.card_le_card him).trans card_image_le
    simp only [card_univ, Fintype.card_prod, Fintype.card_bool, Params] at hcard
    have hr := range_card k K
    rw [Nat.card_eq_fintype_card] at hr
    calc Fintype.card k * f.support.card ≤ Fintype.card k *
          (2*(2*(Fintype.card K * Fintype.card (diff k (R := K)).range))) := by gcongr
         _ = 4*Fintype.card K * (Fintype.card k * Fintype.card (diff k (R := K)).range) := by ring
         _ ≤ 4*(Fintype.card K)^2 := by nlinarith [Nat.mul_le_mul_left (4*Fintype.card K) hr]

end Examples

end OMA.P_mo_262829

open OMA.S_mo_262829 OMA.P_mo_262829 in
theorem OMA.solution : type_of% @OMA.S_mo_262829.main := by
  exact ⟨fun _ _ _ _ _ _ _ hf hd hb => lower hf hd hb, fun k K _ _ _ _ _ _ _ => upper k K⟩

