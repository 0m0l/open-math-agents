import OMAStatements.S_mo_325460
import Mathlib

open OMA.S_mo_325460
open Equiv Equiv.Perm
open scoped BigOperators

namespace OMA

lemma moPowMap {α β : Type*} (s : Perm α) (t : Perm β) (f : α → β)
    (h : ∀ x, f (s x) = t (f x)) (n : ℕ) (x : α) :
    f ((s ^ n) x) = (t ^ n) (f x) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [pow_succ', mul_apply, h, ih]

lemma moPowFixed {α : Type*} (s : Perm α) (x : α) (h : s x = x) (n : ℕ) :
    (s ^ n) x = x := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [pow_succ', mul_apply, ih, h]

lemma moCyclePeriod {α : Type*} [Fintype α] [DecidableEq α]
    (c : Perm α) (hc : c.IsCycle) (x : α) (hx : x ∈ c.support) (n : ℕ) :
    (c ^ n) x = x ↔ c.support.card ∣ n := by
  rw [← hc.orderOf, orderOf_dvd_iff_pow_eq_one]
  refine ⟨?_, fun h => by rw [h]; rfl⟩
  intro h
  ext y
  change (c ^ n) y = y
  by_cases hy : y ∈ c.support
  · obtain ⟨m, hm⟩ := (hc.sameCycle (mem_support.mp hx) (mem_support.mp hy)).exists_nat_pow_eq
    rw [← hm, ← mul_apply, ← pow_add, Nat.add_comm, pow_add, mul_apply, h]
  · exact moPowFixed c y (notMem_support.mp hy) n

abbrev moIndex {α : Type*} [Fintype α] [DecidableEq α] (s : Perm α) :=
  Function.fixedPoints (⇑s) ⊕ {c // c ∈ s.cycleFactorsFinset}

noncomputable def moIdx {α : Type*} [Fintype α] [DecidableEq α] (s : Perm α) (x : α) :
    moIndex s := by
  classical
  exact if h : x ∈ s.support then
    Sum.inr ⟨s.cycleOf x, cycleOf_mem_cycleFactorsFinset_iff.mpr h⟩
    else Sum.inl ⟨x, notMem_support.mp h⟩

noncomputable def moRep {α : Type*} [Fintype α] [DecidableEq α] (s : Perm α) :
    moIndex s → α
  | .inl x => x
  | .inr c => Classical.choose (mem_cycleFactorsFinset_iff.mp c.property).1

lemma moRepMem {α : Type*} [Fintype α] [DecidableEq α] (s : Perm α)
    (c : {c // c ∈ s.cycleFactorsFinset}) : moRep s (.inr c) ∈ c.val.support := by
  apply mem_support.mpr
  exact (Classical.choose_spec (mem_cycleFactorsFinset_iff.mp c.property).1).1

def moLen {α : Type*} [Fintype α] [DecidableEq α] (s : Perm α) : moIndex s → ℕ
  | .inl _ => 1
  | .inr c => c.val.support.card

lemma moIdxOn {α : Type*} [Fintype α] [DecidableEq α] (s : Perm α)
    (c : {c // c ∈ s.cycleFactorsFinset}) {x : α} (hx : x ∈ c.val.support) :
    moIdx s x = .inr c := by
  classical
  have hn := mem_support.mp hx
  rw [(mem_cycleFactorsFinset_iff.mp c.property).2 x hx] at hn
  simp only [moIdx, dif_pos (mem_support.mpr hn), Sum.inr.injEq]
  exact Subtype.ext (cycle_is_cycleOf hx c.property).symm

lemma moInrMem {α : Type*} [Fintype α] [DecidableEq α] (s : Perm α)
    (c : {c // c ∈ s.cycleFactorsFinset}) {x : α} (h : moIdx s x = .inr c) :
    x ∈ c.val.support := by
  classical
  unfold moIdx at h
  split at h
  next hx =>
    have he : s.cycleOf x = c.val := congrArg Subtype.val (Sum.inr.inj h)
    rw [← he, mem_support_cycleOf_iff]
    exact ⟨SameCycle.refl s x, hx⟩
  next hx => contradiction

lemma moIdxRep {α : Type*} [Fintype α] [DecidableEq α] (s : Perm α) (i : moIndex s) :
    moIdx s (moRep s i) = i := by
  classical
  cases i with
  | inl x => simp [moIdx, moRep, notMem_support.mpr x.property]
  | inr c => exact moIdxOn s c (moRepMem s c)

lemma moIdxStep {α : Type*} [Fintype α] [DecidableEq α] (s : Perm α) (x : α) :
    moIdx s (s x) = moIdx s x := by
  classical
  by_cases h : s x = x
  · rw [h]
  · have h' : s (s x) ≠ s x := fun he => h (s.injective he)
    simp only [moIdx, dif_pos (mem_support.mpr h), dif_pos (mem_support.mpr h'),
      Sum.inr.injEq, Subtype.mk.injEq]
    exact (show s.SameCycle x (s x) from ⟨1, by simp⟩).cycleOf_eq.symm

lemma moRepReach {α : Type*} [Fintype α] [DecidableEq α] (s : Perm α) (x : α) :
    ∃ n : ℕ, (s ^ n) (moRep s (moIdx s x)) = x := by
  classical
  by_cases h : x ∈ s.support
  · let c : {c // c ∈ s.cycleFactorsFinset} :=
      ⟨s.cycleOf x, cycleOf_mem_cycleFactorsFinset_iff.mpr h⟩
    have hh := moRepMem s c
    change moRep s (.inr c) ∈ (s.cycleOf x).support at hh
    have hs := (mem_support_cycleOf_iff.mp hh).1.symm
    simpa only [moIdx, dif_pos h] using hs.exists_nat_pow_eq
  · exact ⟨0, by simp only [pow_zero, one_apply, moIdx, dif_neg h, moRep]⟩

lemma moPointPeriod {α : Type*} [Fintype α] [DecidableEq α] (s : Perm α) (x : α) (n : ℕ) :
    (s ^ n) x = x ↔ moLen s (moIdx s x) ∣ n := by
  classical
  by_cases h : x ∈ s.support
  · rw [← cycleOf_pow_apply_self s x n]
    simpa only [moIdx, dif_pos h, moLen] using
      moCyclePeriod (s.cycleOf x) (isCycle_cycleOf s (mem_support.mp h)) x
        (mem_support_cycleOf_iff.mpr ⟨SameCycle.refl s x, h⟩) n
  · simp only [moIdx, dif_neg h, moLen, moPowFixed s x (notMem_support.mp h), one_dvd]

lemma moRepPeriod {α : Type*} [Fintype α] [DecidableEq α] (s : Perm α)
    (i : moIndex s) (n : ℕ) : (s ^ n) (moRep s i) = moRep s i ↔ moLen s i ∣ n := by
  rw [moPointPeriod, moIdxRep]

lemma moPowAgree {α β : Type*} (s : Perm α) (t : Perm β) (x : α) (y : β) (a b : ℕ)
    (h : ∀ n : ℕ, (s ^ n) x = x → (t ^ n) y = y)
    (he : (s ^ a) x = (s ^ b) x) : (t ^ a) y = (t ^ b) y := by
  have hle : ∀ m n : ℕ, m ≤ n → (s ^ m) x = (s ^ n) x → (t ^ m) y = (t ^ n) y := by
    intro m n hm hh
    have hsum : m + (n - m) = n := by omega
    have hh' : (s ^ (n - m)) x = x := (s ^ m).injective (by
      rw [← mul_apply, ← pow_add, hsum, hh])
    rw [← hsum, pow_add, mul_apply, h _ hh']
  rcases le_total a b with hab | hba
  · exact hle a b hab he
  · exact (hle b a hba he.symm).symm

noncomputable def moFixEquiv {α β : Type*} [Fintype α] [DecidableEq α]
    (s : Perm α) (t : Perm β) :
    {f : α → β // ∀ x, f (s x) = t (f x)} ≃
      ((i : moIndex s) → Function.fixedPoints (⇑(t ^ moLen s i))) := by
  classical
  let n (x : α) := Classical.choose (moRepReach s x)
  have hn (x : α) : (s ^ n x) (moRep s (moIdx s x)) = x :=
    Classical.choose_spec (moRepReach s x)
  let eval (v : (i : moIndex s) → Function.fixedPoints (⇑(t ^ moLen s i))) (i : moIndex s) := (v i).val
  have agree (v : (i : moIndex s) → Function.fixedPoints (⇑(t ^ moLen s i)))
      (i : moIndex s) (a b : ℕ) (h : (s ^ a) (moRep s i) = (s ^ b) (moRep s i)) :
      (t ^ a) (eval v i) = (t ^ b) (eval v i) := by
    refine moPowAgree s t _ _ _ _ (fun j hj => ?_) h
    obtain ⟨k, rfl⟩ := (moRepPeriod s i j).mp hj
    rw [pow_mul]
    exact moPowFixed _ _ (v i).property k
  refine
    { toFun := fun f i => ⟨f.val (moRep s i), ?_⟩
      invFun := fun v => ⟨fun x => (t ^ n x) (eval v (moIdx s x)), ?_⟩
      left_inv := ?_
      right_inv := ?_ }
  · change (t ^ moLen s i) (f.val (moRep s i)) = f.val (moRep s i)
    rw [← moPowMap s t f.val f.property, (moRepPeriod s i _).mpr (dvd_refl _)]
  · intro x
    change (t ^ n (s x)) (eval v (moIdx s (s x))) = t ((t ^ n x) (eval v (moIdx s x)))
    rw [moIdxStep, ← mul_apply, ← pow_succ']
    apply agree
    have h := hn (s x)
    rw [moIdxStep] at h
    rw [h, pow_succ', mul_apply, hn]
  · intro f
    apply Subtype.ext
    funext x
    exact (moPowMap s t f.val f.property _ _).symm.trans (congrArg f.val (hn x))
  · intro v
    funext i
    apply Subtype.ext
    change (t ^ n (moRep s i)) (eval v (moIdx s (moRep s i))) = eval v i
    rw [moIdxRep]
    have h := hn (moRep s i)
    rw [moIdxRep] at h
    exact agree v i _ 0 h

end OMA

namespace OMA

def moColor (k : ℕ) (m : Multiset ℕ) (n : ℕ) : ℕ :=
  k - m.sum + (m.map (fun d => if d ∣ n then d else 0)).sum

lemma moColorCard {α : Type*} [Fintype α] [DecidableEq α] (s : Perm α) (n : ℕ) :
    Fintype.card (Function.fixedPoints (⇑(s ^ n))) = moColor (Fintype.card α) s.cycleType n := by
  classical
  let B (i : moIndex s) := {x : α // moIdx s x = i ∧ (s ^ n) x = x}
  let e : Function.fixedPoints (⇑(s ^ n)) ≃ (i : moIndex s) × B i :=
    { toFun := fun x => ⟨moIdx s x.val, ⟨x.val, rfl, x.property⟩⟩
      invFun := fun p => ⟨p.2.val, p.2.property.2⟩
      left_inv := fun _ => rfl
      right_inv := by
        rintro ⟨i, x, hi, hx⟩
        subst i
        rfl }
  have hl (x : Function.fixedPoints (⇑s)) : Fintype.card (B (.inl x)) = 1 := by
    let y : B (.inl x) :=
      ⟨x.val, moIdxRep s (.inl x), moPowFixed s x.val x.property n⟩
    let : Unique (B (.inl x)) :=
      { default := y
        uniq := by
          intro z
          apply Subtype.ext
          have hz := z.property.1
          unfold moIdx at hz
          split at hz
          · contradiction
          · exact congrArg (fun z : Function.fixedPoints (⇑s) => z.val) (Sum.inl.inj hz) }
    exact Fintype.card_unique
  have hr (c : {c // c ∈ s.cycleFactorsFinset}) :
      Fintype.card (B (.inr c)) = if c.val.support.card ∣ n then c.val.support.card else 0 := by
    split_ifs with h
    · let f : B (.inr c) ≃ c.val.support :=
        { toFun := fun x => ⟨x.val, moInrMem s c x.property.1⟩
          invFun := fun x => ⟨x.val, moIdxOn s c x.property, (moPointPeriod s x.val n).mpr
            (by rw [moIdxOn s c x.property]; exact h)⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      rw [Fintype.card_congr f, Fintype.card_coe]
    · apply Fintype.card_eq_zero_iff.mpr
      refine ⟨fun x => h ?_⟩
      have hh := (moPointPeriod s x.val n).mp x.property.2
      rw [x.property.1] at hh
      exact hh
  rw [Fintype.card_congr e, Fintype.card_sigma, Fintype.sum_sum_type]
  simp only [hl, hr, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one]
  rw [card_fixedPoints, moColor, cycleType_def]
  simp only [Multiset.map_map]
  congr 1
  exact Finset.sum_attach s.cycleFactorsFinset (fun c => if c.support.card ∣ n then c.support.card else 0)

def moWeight (k : ℕ) (m L : Multiset ℕ) : ℕ :=
  (L.map (moColor k m)).prod

lemma moFixedWeight {α : Type*} [Fintype α] [DecidableEq α] {k : ℕ}
    (s : Perm α) (t : Perm (Fin k)) :
    Nat.card {f : α → Fin k // ∀ x, f (s x) = t (f x)} =
      moWeight k t.cycleType s.partition.parts := by
  classical
  rw [Nat.card_congr (moFixEquiv s t), Nat.card_eq_fintype_card, Fintype.card_pi,
    Fintype.prod_sum_type]
  rw [moWeight, parts_partition, Multiset.map_add, Multiset.prod_add, Multiset.map_replicate,
    Multiset.prod_replicate, ← sum_cycleType, cycleType_def s, Multiset.map_map]
  have hfix (n : ℕ) : Fintype.card (Function.fixedPoints (⇑(t ^ n))) =
      moColor k t.cycleType n := by
    simpa only [Fintype.card_fin] using moColorCard t n
  simp_rw [hfix]
  simp only [moLen]
  rw [Finset.prod_const, Finset.card_univ, card_fixedPoints, mul_comm]
  congr 1
  exact Finset.prod_attach s.cycleFactorsFinset (fun c => moColor k t.cycleType c.support.card)

lemma moAverage {G : Type} [Group G] [Fintype G] (ρ : G →* Perm (Fin 12)) (k : ℕ)
    (C : List (ℕ × CycleProfile)) (h : hasFaceCycleIndex ρ C) :
    atMost ρ k * (C.map Prod.fst).sum * k.factorial =
      ∑ t : Perm (Fin k), (C.map (fun (m, L) => m * moWeight k t.cycleType (expandProfile L))).sum := by
  classical
  let := coloringAction ρ k
  let X := Fin 12 → Fin k
  let H := G × Perm (Fin k)
  let : Fintype (Quotient (MulAction.orbitRel H X)) := Fintype.ofFinite _
  let (q : H) : Fintype (MulAction.fixedBy X q) := Fintype.ofFinite _
  have hb := MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group H X
  have hG : Fintype.card G = (C.map Prod.fst).sum := by
    simpa using h (fun _ => 1)
  have he (q : H) : Fintype.card (MulAction.fixedBy X q) =
      moWeight k q.2.cycleType (faceCycles (ρ q.1)) := by
    let e : MulAction.fixedBy X q ≃ {f : X // ∀ x, f ((ρ q.1) x) = q.2 (f x)} :=
      { toFun := fun f => ⟨f.val, by
          intro x
          have hh := congrFun f.property ((ρ q.1) x)
          change q.2 (f.val ((ρ q.1).symm ((ρ q.1) x))) = f.val ((ρ q.1) x) at hh
          simpa using hh.symm⟩
        invFun := fun f => ⟨f.val, by
          funext x
          change q.2 (f.val ((ρ q.1).symm x)) = f.val x
          simpa using (f.property ((ρ q.1).symm x)).symm⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [← Nat.card_eq_fintype_card, Nat.card_congr e, moFixedWeight]
    rfl
  change Nat.card (Quotient (MulAction.orbitRel H X)) * _ * _ = _
  have hH : Fintype.card H = Fintype.card G * k.factorial := by
    change Fintype.card (G × Perm (Fin k)) = _
    rw [Fintype.card_prod, Fintype.card_perm, Fintype.card_fin]
  rw [Nat.card_eq_fintype_card, mul_assoc, ← hG, ← hH, ← hb]
  simp only [he]
  rw [Fintype.sum_prod_type_right]
  exact Finset.sum_congr rfl fun t _ => h (moWeight k t.cycleType)

end OMA

namespace OMA

def moProfiles : ℕ → ℕ → Finset (Multiset ℕ)
  | 0, _ => {0}
  | d + 1, k =>
    if d = 0 then {0}
    else (Finset.range (k / (d + 1) + 1)).biUnion fun i =>
      ((moProfiles d (k - i * (d + 1))).image fun m => Multiset.replicate i (d + 1) + m)

lemma moProfilesMem (d k : ℕ) (m : Multiset ℕ)
    (hs : m.sum ≤ k) (hm : ∀ a ∈ m, 2 ≤ a ∧ a ≤ d) : m ∈ moProfiles d k := by
  induction d generalizing k m with
  | zero =>
    have he : m = 0 := Multiset.eq_zero_of_forall_notMem fun a ha => by
      have := hm a ha
      omega
    simp [moProfiles, he]
  | succ d ih =>
    by_cases hd : d = 0
    · have he : m = 0 := Multiset.eq_zero_of_forall_notMem fun a ha => by
        have := hm a ha
        omega
      simp [moProfiles, hd, he]
    · let p := m.filter (· = d + 1)
      let q := m.filter (· ≠ d + 1)
      have hpq : p + q = m := Multiset.filter_add_not _ _
      have hp : p = Multiset.replicate p.card (d + 1) :=
        Multiset.eq_replicate_of_mem fun a ha => (Multiset.mem_filter.mp ha).2
      have hsum : p.card * (d + 1) + q.sum ≤ k := by
        calc
          _ = (p + q).sum := by
            rw [Multiset.sum_add]
            congr 1
            conv_rhs => rw [hp]
            simp [Multiset.sum_replicate]
          _ ≤ k := hpq ▸ hs
      have hi : p.card < k / (d + 1) + 1 := by
        have hle : p.card ≤ k / (d + 1) := (Nat.le_div_iff_mul_le (by omega)).2 (by omega)
        omega
      have hq : q ∈ moProfiles d (k - p.card * (d + 1)) := by
        apply ih _ _ (by omega)
        intro a ha
        have ⟨ha', hne⟩ := Multiset.mem_filter.mp ha
        have ⟨hlo, hhi⟩ := hm a ha'
        exact ⟨hlo, by omega⟩
      rw [moProfiles, if_neg hd]
      exact Finset.mem_biUnion.mpr ⟨p.card, Finset.mem_range.mpr hi,
        Finset.mem_image.mpr ⟨q, hq, by rw [← hp, hpq]⟩⟩

def moMultiplicity (k : ℕ) (m : Multiset ℕ) : ℕ :=
  if m.sum ≤ k ∧ ∀ a ∈ m, 2 ≤ a then
    k.factorial / ((k - m.sum).factorial * m.prod * ∏ n ∈ m.toFinset, (m.count n).factorial)
  else 0

def moTotal (k : ℕ) (C : List (ℕ × CycleProfile)) : ℕ :=
  ∑ m ∈ moProfiles k k, moMultiplicity k m *
    (C.map (fun (n, L) => n * moWeight k m (expandProfile L))).sum

lemma moSumTypes (k : ℕ) (C : List (ℕ × CycleProfile)) :
    (∑ t : Perm (Fin k), (C.map (fun (n, L) => n * moWeight k t.cycleType (expandProfile L))).sum) =
      moTotal k C := by
  classical
  have hm (t : Perm (Fin k)) : t.cycleType ∈ moProfiles k k := by
    have hs : t.cycleType.sum ≤ k := by
      simpa only [sum_cycleType, Fintype.card_fin] using Finset.card_le_univ t.support
    exact moProfilesMem k k t.cycleType hs fun a ha =>
      ⟨two_le_of_mem_cycleType ha, (Multiset.le_sum_of_mem ha).trans hs⟩
  rw [← Finset.sum_fiberwise_of_maps_to (t := moProfiles k k) (fun t _ => hm t)]
  apply Finset.sum_congr rfl
  intro m _
  trans ∑ t ∈ Finset.univ.filter (fun t : Perm (Fin k) => t.cycleType = m),
    (C.map (fun (n, L) => n * moWeight k m (expandProfile L))).sum
  · apply Finset.sum_congr rfl
    intro t ht
    rw [(Finset.mem_filter.mp ht).2]
  · rw [Finset.sum_const, smul_eq_mul]
    congr 1
    have h := card_of_cycleType (Fin k) m
    simpa only [Fintype.card_fin, moMultiplicity] using h

end OMA

namespace OMA

def moQuot (k : ℕ) (C : List (ℕ × CycleProfile)) : ℕ :=
  moTotal k C / ((C.map Prod.fst).sum * k.factorial)

lemma moAtMost {G : Type} [Group G] [Fintype G] (ρ : G →* Perm (Fin 12))
    (C : List (ℕ × CycleProfile)) (h : hasFaceCycleIndex ρ C)
    (hC : 0 < (C.map Prod.fst).sum) (k : ℕ) :
    atMost ρ k = moQuot k C := by
  have he := moAverage ρ k C h
  rw [moSumTypes, mul_assoc] at he
  rw [moQuot, ← he]
  exact (Nat.mul_div_cancel (atMost ρ k) (Nat.mul_pos hC (Nat.factorial_pos k))).symm

def moResult (C : List (ℕ × CycleProfile)) : List ℕ :=
  (List.range 12).map (fun i => moQuot (i + 1) C - moQuot i C)

lemma moCounts {G : Type} [Group G] [Fintype G] (ρ : G →* Perm (Fin 12))
    (C : List (ℕ × CycleProfile)) (h : hasFaceCycleIndex ρ C)
    (hC : 0 < (C.map Prod.fst).sum) :
    partitionCounts ρ = moResult C := by
  simp only [partitionCounts, moResult, moAtMost ρ C h hC]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
lemma moRotationResult :
    moResult rotations = [1, 55, 1561, 10517, 23425, 22510, 10729, 2782, 416, 41, 3, 1] := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
lemma moFullResult :
    moResult fullSymmetries = [1, 45, 911, 5597, 12207, 11690, 5637, 1508, 246, 29, 3, 1] := by
  decide +kernel

end OMA

theorem OMA.solution : type_of% @OMA.S_mo_325460.main := by
  intro G _ _ ρ
  constructor
  · intro h
    exact (OMA.moCounts ρ rotations h (by decide)).trans OMA.moRotationResult
  · intro h
    exact (OMA.moCounts ρ fullSymmetries h (by decide)).trans OMA.moFullResult
