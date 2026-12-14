import OMAReductions.R_mo_13128_R1

open OMA.S_mo_13128

private def natDist (a b : ℕ) : ℕ :=
  (a - b) + (b - a)

private lemma primrec_natDist : Primrec₂ natDist :=
  Primrec.nat_add.comp Primrec.nat_sub (Primrec.nat_sub.comp Primrec.snd Primrec.fst)

private lemma natDist_cast (a b : ℕ) : (natDist a b : ℚ) = |(a : ℚ) - (b : ℚ)| := by
  unfold natDist
  rcases le_total a b with h | h
  · have h1 : a - b = 0 := Nat.sub_eq_zero_of_le h
    have h2 : (a : ℚ) ≤ (b : ℚ) := Nat.cast_le.mpr h
    rw [h1, zero_add, Nat.cast_sub h, abs_of_nonpos (by linarith), neg_sub]
  · have h1 : b - a = 0 := Nat.sub_eq_zero_of_le h
    have h2 : (b : ℚ) ≤ (a : ℚ) := Nat.cast_le.mpr h
    rw [h1, add_zero, Nat.cast_sub h, abs_of_nonneg (by linarith)]

private lemma natDist_pos {a b : ℕ} (h : a ≠ b) : 0 < natDist a b := by
  unfold natDist
  omega

private def prodUpTo {β : Type*} (g : β → ℕ → ℕ) (b : β) (n : ℕ) : ℕ :=
  Nat.rec 1 (fun k ih => ih * g b k) n

private lemma primrec_prodUpTo {β : Type*} [Primcodable β] {g : β → ℕ → ℕ}
    (hg : Primrec₂ g) : Primrec₂ (prodUpTo g) :=
  Primrec.nat_rec (Primrec.const 1)
    (Primrec.nat_mul.comp (Primrec.snd.comp Primrec.snd)
      (hg.comp Primrec.fst (Primrec.fst.comp Primrec.snd))).to₂

private lemma prodUpTo_eq_prod {β : Type*} (g : β → ℕ → ℕ) (b : β) (n : ℕ) :
    prodUpTo g b n = ∏ k ∈ Finset.range n, g b k := by
  induction n with
  | zero => simp [prodUpTo]
  | succ k ih =>
    change prodUpTo g b k * g b k = _
    rw [ih, Finset.prod_range_succ]

private def sumUpTo {β : Type*} (g : β → ℕ → ℕ) (b : β) (n : ℕ) : ℕ :=
  Nat.rec 0 (fun k ih => ih + g b k) n

private lemma primrec_sumUpTo {β : Type*} [Primcodable β] {g : β → ℕ → ℕ}
    (hg : Primrec₂ g) : Primrec₂ (sumUpTo g) :=
  Primrec.nat_rec (Primrec.const 0)
    (Primrec.nat_add.comp (Primrec.snd.comp Primrec.snd)
      (hg.comp Primrec.fst (Primrec.fst.comp Primrec.snd))).to₂

private lemma sumUpTo_eq_sum {β : Type*} (g : β → ℕ → ℕ) (b : β) (n : ℕ) :
    sumUpTo g b n = ∑ k ∈ Finset.range n, g b k := by
  induction n with
  | zero => simp [sumUpTo]
  | succ k ih =>
    change sumUpTo g b k + g b k = _
    rw [ih, Finset.sum_range_succ]

private lemma getD_eq_get (v : List ℕ) (i : Fin v.length) :
    v.getD i.val 0 = v.get i := by
  simp [List.getD_eq_getElem?_getD]

private def factorStep (vi : List ℕ × ℕ) (j : ℕ) : ℕ :=
  if j = vi.2 then 1 else natDist (vi.1.getD vi.2 0) (vi.1.getD j 0)

private lemma primrec_factorStep : Primrec₂ factorStep :=
  Primrec.ite (Primrec.eq.comp Primrec.snd (Primrec.snd.comp Primrec.fst))
    (Primrec.const 1)
    (primrec_natDist.comp
      ((Primrec.list_getD 0).comp (Primrec.fst.comp Primrec.fst) (Primrec.snd.comp Primrec.fst))
      ((Primrec.list_getD 0).comp (Primrec.fst.comp Primrec.fst) Primrec.snd))

private def denom (v : List ℕ) (i : ℕ) : ℕ :=
  prodUpTo factorStep (v, i) v.length

private lemma primrec_denom : Primrec₂ denom :=
  (primrec_prodUpTo primrec_factorStep).comp Primrec.id (Primrec.list_length.comp Primrec.fst)

private def numWeightStep (vi : List ℕ × ℕ) (k : ℕ) : ℕ :=
  if k = vi.2 then 1 else denom vi.1 k

private lemma primrec_numWeightStep : Primrec₂ numWeightStep :=
  Primrec.ite (Primrec.eq.comp Primrec.snd (Primrec.snd.comp Primrec.fst))
    (Primrec.const 1)
    (primrec_denom.comp (Primrec.fst.comp Primrec.fst) Primrec.snd)

private def numWeight (v : List ℕ) (i : ℕ) : ℕ :=
  prodUpTo numWeightStep (v, i) v.length

private lemma primrec_numWeight : Primrec₂ numWeight :=
  (primrec_prodUpTo primrec_numWeightStep).comp Primrec.id (Primrec.list_length.comp Primrec.fst)

private def totProd (v : List ℕ) : ℕ :=
  prodUpTo denom v v.length

private def numMassStep (vmr : (List ℕ × ℕ) × ℕ) (i : ℕ) : ℕ :=
  if vmr.1.1.getD i 0 % vmr.1.2 = vmr.2 then numWeight vmr.1.1 i else 0

private lemma primrec_numMassStep : Primrec₂ numMassStep :=
  let pv := Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
  let pM := Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
  let pr := Primrec.snd.comp Primrec.fst
  let pi := Primrec.snd
  Primrec.ite
    (Primrec.eq.comp (Primrec.nat_mod.comp ((Primrec.list_getD 0).comp pv pi) pM) pr)
    (primrec_numWeight.comp pv pi)
    (Primrec.const 0)

private def numMass (vm : List ℕ × ℕ) (r : ℕ) : ℕ :=
  sumUpTo numMassStep (vm, r) vm.1.length

private lemma primrec_numMass : Primrec₂ numMass :=
  (primrec_sumUpTo primrec_numMassStep).comp Primrec.id
    (Primrec.list_length.comp (Primrec.fst.comp Primrec.fst))

private lemma denom_cast_eq (v : List ℕ) (i : Fin v.length) :
    (denom v i.val : ℚ) = ∏ j ∈ Finset.univ.erase i, |(v.get i : ℚ) - v.get j| := by
  unfold denom
  rw [prodUpTo_eq_prod, Nat.cast_prod, Finset.prod_range]
  have hcongr : ∏ j : Fin v.length, (factorStep (v, i.val) j.val : ℚ) =
      ∏ j : Fin v.length, (if j = i then (1 : ℚ) else |(v.get i : ℚ) - v.get j|) := by
    refine Finset.prod_congr rfl fun j _ => ?_
    unfold factorStep
    dsimp only
    by_cases hji : j = i
    · subst hji
      simp
    · have hval : j.val ≠ i.val := fun h => hji (Fin.ext h)
      rw [if_neg hval, if_neg hji, getD_eq_get v i, getD_eq_get v j, natDist_cast]
  rw [hcongr, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  simp only [↓reduceIte, one_mul]
  refine Finset.prod_congr rfl fun j hj => ?_
  rw [if_neg (Finset.ne_of_mem_erase hj)]

private lemma denom_pos {v : List ℕ} (hmono : StrictMono v.get) (i : Fin v.length) :
    0 < denom v i.val := by
  unfold denom
  rw [prodUpTo_eq_prod]
  refine Finset.prod_pos fun j hj => ?_
  have hj_lt : j < v.length := Finset.mem_range.mp hj
  unfold factorStep
  dsimp only
  split_ifs with hji
  · omega
  · refine natDist_pos ?_
    rw [getD_eq_get v i, getD_eq_get v ⟨j, hj_lt⟩]
    intro heq
    exact hji (congrArg Fin.val (hmono.injective heq)).symm

private lemma numWeight_mul_denom (v : List ℕ) (i : Fin v.length) :
    denom v i.val * numWeight v i.val = totProd v := by
  unfold numWeight totProd
  rw [prodUpTo_eq_prod, prodUpTo_eq_prod]
  have hi_mem : i.val ∈ Finset.range v.length := Finset.mem_range.mpr i.isLt
  rw [← Finset.mul_prod_erase (Finset.range v.length) (denom v) hi_mem]
  congr 1
  rw [← Finset.mul_prod_erase (Finset.range v.length) (numWeightStep (v, i.val)) hi_mem]
  unfold numWeightStep
  simp only [↓reduceIte, one_mul]
  refine Finset.prod_congr rfl fun k hk => ?_
  rw [if_neg (Finset.ne_of_mem_erase hk)]

private lemma totProd_pos {v : List ℕ} (hmono : StrictMono v.get) :
    0 < totProd v := by
  unfold totProd
  rw [prodUpTo_eq_prod]
  exact Finset.prod_pos fun i hi => denom_pos hmono ⟨i, Finset.mem_range.mp hi⟩

private lemma numWeight_cast {v : List ℕ} (hmono : StrictMono v.get) (i : Fin v.length) :
    (numWeight v i.val : ℚ) = (totProd v : ℚ) * weight v i := by
  unfold weight
  rw [← denom_cast_eq v i]
  have hden_ne : (denom v i.val : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt (denom_pos hmono i))
  have hmul : (denom v i.val : ℚ) * (numWeight v i.val : ℚ) = (totProd v : ℚ) := by
    exact_mod_cast numWeight_mul_denom v i
  rw [← hmul, mul_comm (denom v i.val : ℚ), mul_assoc, mul_inv_cancel₀ hden_ne, mul_one]

private lemma numMass_cast {v : List ℕ} (hmono : StrictMono v.get) (M r : ℕ) :
    (numMass (v, M) r : ℚ) = (totProd v : ℚ) * mass v M r := by
  unfold numMass mass
  rw [sumUpTo_eq_sum, Nat.cast_sum, Finset.sum_range, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold numMassStep
  dsimp only
  rw [getD_eq_get v i]
  split_ifs with hmod
  · exact numWeight_cast hmono i
  · simp

private lemma primrecPred_forall_range {β : Type*} [Primcodable β] {f : β → ℕ}
    {R : ℕ → β → Prop} (hf : Primrec f) (hR : PrimrecRel R) :
    PrimrecPred (fun b : β => ∀ x ∈ List.range (f b), R x b) :=
  (((PrimrecRel.forall_mem_list hR).comp
    (Primrec.list_range.comp Primrec.fst) Primrec.snd).primrecRel).comp hf Primrec.id

private abbrev GoodPred (x : (ℕ × ℕ) × List ℕ) : Prop :=
  (x.1.1 = 0 ∧ x.2 = []) ∨
  (0 < x.1.1 ∧
   x.2.length = x.1.1 ∧
   x.2.head? = some 0 ∧
   (∀ i ∈ List.range x.2.length, ∀ j ∈ List.range i, x.2.getD j 0 < x.2.getD i 0) ∧
   (∀ i ∈ List.range x.2.length, x.2.getD i 0 % 2 = i % 2) ∧
   0 < x.1.2 ∧
   (∀ r ∈ List.range x.1.2, numMass (x.2, x.1.2) r = numMass (x.2, x.1.2) 0))

private lemma primrecPred_GoodPred : PrimrecPred GoodPred := by
  have hR1 : PrimrecRel (fun (j : ℕ) (iv : ℕ × List ℕ) => iv.2.getD j 0 < iv.2.getD iv.1 0) :=
    Primrec.nat_lt.comp
      ((Primrec.list_getD 0).comp (Primrec.snd.comp Primrec.snd) Primrec.fst)
      ((Primrec.list_getD 0).comp (Primrec.snd.comp Primrec.snd) (Primrec.fst.comp Primrec.snd))
  have hR2 : PrimrecRel (fun (i : ℕ) (v : List ℕ) =>
      ∀ j ∈ List.range i, v.getD j 0 < v.getD i 0) :=
    (primrecPred_forall_range Primrec.fst hR1).primrecRel
  have hMono : PrimrecPred (fun v : List ℕ =>
      ∀ i ∈ List.range v.length, ∀ j ∈ List.range i, v.getD j 0 < v.getD i 0) :=
    primrecPred_forall_range Primrec.list_length hR2
  have hRpar : PrimrecRel (fun (i : ℕ) (v : List ℕ) => v.getD i 0 % 2 = i % 2) :=
    Primrec.eq.comp
      (Primrec.nat_mod.comp ((Primrec.list_getD 0).comp Primrec.snd Primrec.fst) (Primrec.const 2))
      (Primrec.nat_mod.comp Primrec.fst (Primrec.const 2))
  have hPar : PrimrecPred (fun v : List ℕ =>
      ∀ i ∈ List.range v.length, v.getD i 0 % 2 = i % 2) :=
    primrecPred_forall_range Primrec.list_length hRpar
  have hRbal : PrimrecRel (fun (r : ℕ) (vm : List ℕ × ℕ) => numMass vm r = numMass vm 0) :=
    Primrec.eq.comp
      (primrec_numMass.comp Primrec.snd Primrec.fst)
      (primrec_numMass.comp Primrec.snd (Primrec.const 0))
  have hBal : PrimrecPred (fun vm : List ℕ × ℕ =>
      ∀ r ∈ List.range vm.2, numMass vm r = numMass vm 0) :=
    primrecPred_forall_range Primrec.snd hRbal
  have pN := Primrec.fst.comp (Primrec.fst (α := ℕ × ℕ) (β := List ℕ))
  have pM := Primrec.snd.comp (Primrec.fst (α := ℕ × ℕ) (β := List ℕ))
  have pv := Primrec.snd (α := ℕ × ℕ) (β := List ℕ)
  exact PrimrecPred.or
    (PrimrecPred.and (Primrec.eq.comp pN (Primrec.const 0)) (Primrec.eq.comp pv (Primrec.const [])))
    (PrimrecPred.and (Primrec.nat_lt.comp (Primrec.const 0) pN) <|
     PrimrecPred.and (Primrec.eq.comp (Primrec.list_length.comp pv) pN) <|
     PrimrecPred.and (Primrec.eq.comp (Primrec.list_head?.comp pv) (Primrec.const (some 0))) <|
     PrimrecPred.and (hMono.comp pv) <|
     PrimrecPred.and (hPar.comp pv) <|
     PrimrecPred.and (Primrec.nat_lt.comp (Primrec.const 0) pM) <|
     hBal.comp (Primrec.pair pv pM))

private lemma GoodPred_iff_of_pos {N M : ℕ} (hN : 0 < N) (v : List ℕ) :
    GoodPred ((N, M), v) ↔ Valid N v ∧ OMA.S_mo_13128.Balanced v M := by
  unfold GoodPred Valid OMA.S_mo_13128.Balanced
  dsimp only
  constructor
  · rintro (⟨h0, _⟩ | ⟨_, hlen, hhead, hmono_raw, hpar_raw, hM, hbal_raw⟩)
    · omega
    · have hmono : StrictMono v.get := by
        intro a b hab
        have hlt := hmono_raw b.val (List.mem_range.mpr b.isLt) a.val (List.mem_range.mpr hab)
        rwa [getD_eq_get v a, getD_eq_get v b] at hlt
      have hpar : ∀ i : Fin v.length, v.get i % 2 = i.val % 2 := by
        intro i
        have hp := hpar_raw i.val (List.mem_range.mpr i.isLt)
        rwa [getD_eq_get v i] at hp
      have htot_ne : (totProd v : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (ne_of_gt (totProd_pos hmono))
      have hmass_eq : ∀ r < M, mass v M r = mass v M 0 := by
        intro r hr
        have hq : (numMass (v, M) r : ℚ) = (numMass (v, M) 0 : ℚ) := by
          exact_mod_cast hbal_raw r (List.mem_range.mpr hr)
        rw [numMass_cast hmono, numMass_cast hmono] at hq
        exact mul_left_cancel₀ htot_ne hq
      exact ⟨⟨hlen, hhead, hmono, hpar⟩, hM, fun r s =>
        (hmass_eq r.val r.isLt).trans (hmass_eq s.val s.isLt).symm⟩
  · rintro ⟨⟨hlen, hhead, hmono, hpar⟩, hM, hbal⟩
    right
    refine ⟨hN, hlen, hhead, ?_, ?_, hM, ?_⟩
    · intro i hi j hj
      have hi_lt : i < v.length := List.mem_range.mp hi
      have hj_lt : j < v.length := lt_trans (List.mem_range.mp hj) hi_lt
      rw [getD_eq_get v ⟨j, hj_lt⟩, getD_eq_get v ⟨i, hi_lt⟩]
      exact hmono (List.mem_range.mp hj)
    · intro i hi
      have hi_lt : i < v.length := List.mem_range.mp hi
      rw [getD_eq_get v ⟨i, hi_lt⟩]
      exact hpar ⟨i, hi_lt⟩
    · intro r hr
      have hr_lt : r < M := List.mem_range.mp hr
      have hq : (numMass (v, M) r : ℚ) = (numMass (v, M) 0 : ℚ) := by
        rw [numMass_cast hmono, numMass_cast hmono]
        exact congrArg ((totProd v : ℚ) * ·) (hbal ⟨r, hr_lt⟩ ⟨0, hM⟩)
      exact Nat.cast_inj.mp hq

private def goodB (p : ℕ × ℕ) (v : List ℕ) : Bool :=
  decide (GoodPred (p, v))

private lemma primrec_goodB : Primrec₂ goodB :=
  primrecPred_GoodPred.decide

private lemma goodB_eq_true_iff (p : ℕ × ℕ) (v : List ℕ) :
    goodB p v = true ↔ GoodPred (p, v) :=
  decide_eq_true_iff

private def step (p : ℕ × ℕ) (c : ℕ) : Option (List ℕ) :=
  (Encodable.decode (α := List ℕ) c).bind fun v =>
    bif goodB p v then some v else none

private lemma computable_step : Computable₂ step := by
  refine Primrec₂.to_comp ?_
  unfold step
  exact Primrec.bind_decode_iff.2
    (Primrec.cond primrec_goodB (Primrec.option_some.comp Primrec.snd) (Primrec.const none))

theorem OMA.solution : OMA.R_mo_13128_R1.H3 := by
  intro f hf hfeas
  let searchPart : ℕ →. List ℕ := fun N => Nat.rfindOpt (step (N, f N))
  have hpart : Partrec searchPart :=
    (Partrec.rfindOpt computable_step).comp (Computable.id.pair hf)
  have hdom : ∀ N : ℕ, (searchPart N).Dom := by
    intro N
    rw [Nat.rfindOpt_dom]
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · refine ⟨Encodable.encode ([] : List ℕ), [], ?_⟩
      have hg : goodB (0, f 0) [] = true := by
        rw [goodB_eq_true_iff]
        exact Or.inl ⟨rfl, rfl⟩
      simp [step, hg]
    · obtain ⟨v, hv, hbal⟩ := hfeas N hN
      refine ⟨Encodable.encode v, v, ?_⟩
      have hg : goodB (N, f N) v = true := by
        rw [goodB_eq_true_iff, GoodPred_iff_of_pos hN]
        exact ⟨hv, hbal⟩
      simp [step, hg]
  let spectra : ℕ → List ℕ := fun N => (searchPart N).get (hdom N)
  refine ⟨spectra, Partrec.of_eq_tot hpart (fun N => Part.get_mem (hdom N)), ?_⟩
  intro N hN
  obtain ⟨c, hc⟩ := Nat.rfindOpt_spec (Part.get_mem (hdom N))
  have hg : goodB (N, f N) (spectra N) = true := by
    simp only [step, Option.mem_def, Option.bind_eq_some_iff] at hc
    obtain ⟨v, _, hv⟩ := hc
    cases hgb : goodB (N, f N) v
    · simp [hgb] at hv
    · simp [hgb] at hv
      subst hv
      exact hgb
  rwa [goodB_eq_true_iff, GoodPred_iff_of_pos hN] at hg
