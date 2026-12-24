import OMAStatements.S_mo_124149

namespace Mo124149Proof

open OMA.S_mo_124149 Polynomial

/-! ### Section 0: Syntax & basic helpers -/

lemma isUnit_of_mul_eq_one_comm {R : Type*} [CommRing R] (a b : R) (h : a * b = 1) :
    IsUnit a :=
  ⟨⟨a, b, h, mul_comm a b ▸ h⟩, rfl⟩

lemma list_sum_map_toList {α M : Type*} [AddCommMonoid M] (s : Finset α) (f : α → M) :
    (s.toList.map f).sum = ∑ x ∈ s, f x := by
  have h1 : (s.toList : Multiset α) = s.val := Finset.coe_toList s
  rw [Finset.sum_eq_multiset_sum, ← h1, Multiset.map_coe, Multiset.sum_coe]

lemma getLastD_ofFn {α : Type*} (f : ℕ → α) (n : ℕ) (d : α) :
    (List.ofFn (fun i : Fin (n + 1) => f i.val)).getLastD d = f n := by
  induction n generalizing f d with
  | zero => rfl
  | succ n ih =>
    rw [List.ofFn_succ, List.getLastD_cons]
    exact ih (fun i => f (i + 1)) (f 0)

def termPow {k : Type} (t : RingTerm k) : ℕ → RingTerm k
  | 0 => .one
  | n + 1 => .mul (termPow t n) t

lemma eval_termPow {k R : Type} [CommSemiring k] [CommRing R] [Algebra k R]
    (α : ℕ → R) (t : RingTerm k) : ∀ n, (termPow t n).eval α = (t.eval α) ^ n
  | 0 => by simp [termPow, RingTerm.eval]
  | n + 1 => by simp [termPow, RingTerm.eval, eval_termPow, pow_succ]

def termSub {k : Type} (t₁ t₂ : RingTerm k) : RingTerm k := .add t₁ (.neg t₂)

lemma eval_termSub {k R : Type} [CommSemiring k] [CommRing R] [Algebra k R]
    (α : ℕ → R) (t₁ t₂ : RingTerm k) :
    (termSub t₁ t₂).eval α = t₁.eval α - t₂.eval α := by
  simp [termSub, RingTerm.eval, sub_eq_add_neg]

def termSum {k : Type} : List (RingTerm k) → RingTerm k
  | [] => .zero
  | t :: ts => .add t (termSum ts)

lemma eval_termSum {k R : Type} [CommSemiring k] [CommRing R] [Algebra k R]
    (α : ℕ → R) : ∀ ts : List (RingTerm k),
      (termSum ts).eval α = (ts.map (RingTerm.eval α)).sum
  | [] => rfl
  | t :: ts => by simp [termSum, RingTerm.eval, eval_termSum]

def termVars {k : Type} : RingTerm k → Finset ℕ
  | .const _ => ∅
  | .witness n => {n}
  | .zero => ∅
  | .one => ∅
  | .add t₁ t₂ => termVars t₁ ∪ termVars t₂
  | .neg t => termVars t
  | .mul t₁ t₂ => termVars t₁ ∪ termVars t₂

def litVars {k : Type} : RingLit k → Finset ℕ
  | .eq t₁ t₂ => termVars t₁ ∪ termVars t₂
  | .ne t₁ t₂ => termVars t₁ ∪ termVars t₂

lemma eval_congr {k R : Type} [CommSemiring k] [CommRing R] [Algebra k R]
    {α β : ℕ → R} (t : RingTerm k) (h : ∀ i ∈ termVars t, α i = β i) :
    t.eval α = t.eval β := by
  induction t with
  | const _ | zero | one => rfl
  | witness n => exact h n (Finset.mem_singleton_self n)
  | neg t ih => simp [RingTerm.eval, ih h]
  | add t₁ t₂ ih₁ ih₂ =>
    simp [RingTerm.eval,
      ih₁ (fun i hi => h i (Finset.mem_union_left _ hi)),
      ih₂ (fun i hi => h i (Finset.mem_union_right _ hi))]
  | mul t₁ t₂ ih₁ ih₂ =>
    simp [RingTerm.eval,
      ih₁ (fun i hi => h i (Finset.mem_union_left _ hi)),
      ih₂ (fun i hi => h i (Finset.mem_union_right _ hi))]

lemma holds_congr {k R : Type} [CommSemiring k] [CommRing R] [Algebra k R]
    {α β : ℕ → R} (φ : RingLit k) (h : ∀ i ∈ litVars φ, α i = β i) :
    φ.Holds α ↔ φ.Holds β := by
  cases φ with
  | eq t₁ t₂ =>
    simp only [RingLit.Holds]
    rw [eval_congr t₁ (fun i hi => h i (Finset.mem_union_left _ hi)),
        eval_congr t₂ (fun i hi => h i (Finset.mem_union_right _ hi))]
  | ne t₁ t₂ =>
    simp only [RingLit.Holds]
    rw [eval_congr t₁ (fun i hi => h i (Finset.mem_union_left _ hi)),
        eval_congr t₂ (fun i hi => h i (Finset.mem_union_right _ hi))]

noncomputable def freshBound {k : Type} (p : Set (RingLit k)) (hp : p.Finite) : ℕ :=
  (hp.toFinset.biUnion litVars).sup id + 1

lemma lt_freshBound {k : Type} {p : Set (RingLit k)} (hp : p.Finite)
    {φ : RingLit k} (hφ : φ ∈ p) {i : ℕ} (hi : i ∈ litVars φ) :
    i < freshBound p hp := by
  unfold freshBound
  have hmem : i ∈ hp.toFinset.biUnion litVars :=
    Finset.mem_biUnion.mpr ⟨φ, hp.mem_toFinset.mpr hφ, hi⟩
  exact Nat.lt_succ_of_le (Finset.le_sup (f := id) hmem)

lemma eval_map_algHom {k R S : Type} [CommSemiring k] [CommRing R] [CommRing S]
    [Algebra k R] [Algebra k S] (f : R →ₐ[k] S) (α : ℕ → R) (t : RingTerm k) :
    t.eval (f ∘ α) = f (t.eval α) := by
  induction t with
  | const a => simp [RingTerm.eval]
  | witness n => rfl
  | zero => simp [RingTerm.eval]
  | one => simp [RingTerm.eval]
  | neg t ih => simp [RingTerm.eval, ih]
  | add t₁ t₂ ih₁ ih₂ => simp [RingTerm.eval, ih₁, ih₂]
  | mul t₁ t₂ ih₁ ih₂ => simp [RingTerm.eval, ih₁, ih₂]

lemma holds_map_algHom_inj {k R S : Type} [CommSemiring k] [CommRing R] [CommRing S]
    [Algebra k R] [Algebra k S] (f : R →ₐ[k] S) (hf : Function.Injective f)
    (α : ℕ → R) (φ : RingLit k) : φ.Holds (f ∘ α) ↔ φ.Holds α := by
  cases φ with
  | eq t₁ t₂ => simp [RingLit.Holds, eval_map_algHom, hf.eq_iff]
  | ne t₁ t₂ => simp [RingLit.Holds, eval_map_algHom, hf.ne_iff]

/-! ### Section 1: Module.length, Artinian/Noetherian, and TruncPoly -/

lemma module_length_eq_iSup {R M : Type} [Ring R] [AddCommGroup M] [Module R M] :
    Module.length R M = ⨆ s : LTSeries (Submodule R M), (s.length : ℕ∞) := by
  unfold Module.length
  have h := Order.krullDim_eq_iSup_length (α := Submodule R M)
  simp only [h, WithBot.unbot_coe]

lemma length_le_iff_ltSeries {R : Type} [CommRing R] (l : ℕ) :
    Module.length R R ≤ (l : ℕ∞) ↔ ∀ s : LTSeries (Submodule R R), s.length ≤ l := by
  rw [module_length_eq_iSup, iSup_le_iff]
  simp

lemma acc_lt_of_ltSeries_bound {α : Type*} [Preorder α] :
    ∀ (k : ℕ) (a : α), (∀ s : LTSeries α, s.last = a → s.length ≤ k) → Acc (· < ·) a
  | 0, a, h => Acc.intro a fun b hb => by
      let s : LTSeries α :=
        { length := 1
          toFun := fun i => if i.val = 0 then b else a
          step := fun i => by
            show (if i.castSucc.val = 0 then b else a) < (if i.succ.val = 0 then b else a)
            simp [hb] }
      have := h s (by simp [s, RelSeries.last])
      simp [s] at this
  | k + 1, a, h => Acc.intro a fun b hb =>
      acc_lt_of_ltSeries_bound k b fun s hs => by
        let s' : LTSeries α :=
          { length := s.length + 1
            toFun := fun i => if hi : i.val ≤ s.length then s ⟨i.val, Nat.lt_succ_of_le hi⟩ else a
            step := fun i => by
              show (if hi : i.castSucc.val ≤ s.length then
                      s ⟨i.castSucc.val, Nat.lt_succ_of_le hi⟩ else a) <
                   (if hi : i.succ.val ≤ s.length then
                      s ⟨i.succ.val, Nat.lt_succ_of_le hi⟩ else a)
              by_cases h1 : i.val < s.length
              · have hc1 : i.castSucc.val ≤ s.length := by simp; omega
                have hc2 : i.succ.val ≤ s.length := by simp; omega
                rw [dif_pos hc1, dif_pos hc2]
                exact s.strictMono (by simp [Fin.lt_def])
              · have heq : i.val = s.length := by omega
                have hc1 : i.castSucc.val ≤ s.length := by simp [heq]
                have hc2 : ¬ (i.succ.val ≤ s.length) := by simp [heq]
                rw [dif_pos hc1, dif_neg hc2]
                have hlast : s ⟨i.castSucc.val, Nat.lt_succ_of_le hc1⟩ = s.last := by
                  congr 1; ext; simp [heq]
                rw [hlast, hs]
                exact hb }
        have hlast : s'.last = a := by
          simp [s', RelSeries.last]
        have hlen := h s' hlast
        simp [s'] at hlen
        exact hlen

lemma acc_gt_of_ltSeries_bound {α : Type*} [Preorder α] :
    ∀ (k : ℕ) (a : α), (∀ s : LTSeries α, s.head = a → s.length ≤ k) → Acc (· > ·) a
  | 0, a, h => Acc.intro a fun b hb => by
      let s : LTSeries α :=
        { length := 1
          toFun := fun i => if i.val = 0 then a else b
          step := fun i => by
            show (if i.castSucc.val = 0 then a else b) < (if i.succ.val = 0 then a else b)
            simp [hb] }
      have := h s (by simp [s, RelSeries.head])
      simp [s] at this
  | k + 1, a, h => Acc.intro a fun b hb =>
      acc_gt_of_ltSeries_bound k b fun s hs => by
        let s' : LTSeries α :=
          { length := s.length + 1
            toFun := fun i => if hi : i.val = 0 then a else s ⟨i.val - 1, by omega⟩
            step := fun i => by
              show (if hi : i.castSucc.val = 0 then a else s ⟨i.castSucc.val - 1, by omega⟩) <
                   (if hi : i.succ.val = 0 then a else s ⟨i.succ.val - 1, by omega⟩)
              have hc2 : i.succ.val ≠ 0 := by simp
              by_cases h0 : i.val = 0
              · have hc1 : i.castSucc.val = 0 := by simp [h0]
                rw [dif_pos hc1, dif_neg hc2]
                have hhd : s ⟨i.succ.val - 1, by omega⟩ = s.head := by
                  congr 1; ext; simp [h0]
                rw [hhd, hs]
                exact hb
              · have hc1 : i.castSucc.val ≠ 0 := by simpa using h0
                rw [dif_neg hc1, dif_neg hc2]
                exact s.strictMono (by
                  simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ]; omega) }
        have hhead : s'.head = a := by
          simp [s', RelSeries.head]
        have hlen := h s' hhead
        simp [s'] at hlen
        exact hlen

lemma isArtinianRing_of_ltSeries_le {R : Type} [CommRing R] (l : ℕ)
    (h : ∀ s : LTSeries (Submodule R R), s.length ≤ l) : IsArtinianRing R :=
  ⟨⟨fun a => acc_lt_of_ltSeries_bound l a (fun s _ => h s)⟩⟩

lemma isNoetherianRing_of_ltSeries_le {R : Type} [CommRing R] (l : ℕ)
    (h : ∀ s : LTSeries (Submodule R R), s.length ≤ l) : IsNoetherianRing R := by
  rw [IsNoetherianRing, isNoetherian_iff]
  exact ⟨fun a => acc_gt_of_ltSeries_bound l a (fun s _ => h s)⟩

lemma length_le_iff_forall_tuple {R : Type} [CommRing R] (l : ℕ) :
    Module.length R R ≤ (l : ℕ∞) ↔
      ∀ a : Fin (l + 1) → R,
        ∃ (j : Fin (l + 1)) (c : Fin (l + 1) → R),
          a j = ∑ i ∈ Finset.univ.filter (fun i : Fin (l + 1) => j < i), c i * a i := by
  classical
  rw [length_le_iff_ltSeries]
  constructor
  · intro hlen a
    let J : Fin (l + 2) → Ideal R :=
      fun m => Ideal.span {x : R | ∃ i : Fin (l + 1), m.val ≤ i.val ∧ a i = x}
    have hanti : ∀ m : Fin (l + 1), J m.succ ≤ J m.castSucc := by
      intro m
      apply Ideal.span_mono
      rintro x ⟨i, hi, rfl⟩
      exact ⟨i, by simp [Fin.succ, Fin.castSucc] at hi ⊢; omega, rfl⟩
    have hex : ∃ j : Fin (l + 1), J j.castSucc = J j.succ := by
      by_contra hne
      push Not at hne
      let s : LTSeries (Submodule R R) :=
        { length := l + 1
          toFun := fun m => J ⟨l + 1 - m.val, by omega⟩
          step := fun m => by
            let j : Fin (l + 1) := ⟨l - m.val, by omega⟩
            have h1 : (⟨l + 1 - m.castSucc.val, by omega⟩ : Fin (l + 2)) = j.succ := by
              ext; simp only [Fin.val_succ, Fin.val_castSucc, j]; omega
            have h2 : (⟨l + 1 - m.succ.val, by omega⟩ : Fin (l + 2)) = j.castSucc := by
              ext; simp only [Fin.val_castSucc, Fin.val_succ, j]; omega
            show J ⟨l + 1 - m.castSucc.val, by omega⟩ < J ⟨l + 1 - m.succ.val, by omega⟩
            rw [h1, h2]
            exact lt_of_le_of_ne (hanti j) (hne j).symm }
      have := hlen s
      simp [s] at this
    obtain ⟨j, hj⟩ := hex
    have hmem : a j ∈ J j.succ := by
      rw [← hj]
      exact Ideal.subset_span ⟨j, le_rfl, rfl⟩
    have hset : {x : R | ∃ i : Fin (l + 1), j.succ.val ≤ i.val ∧ a i = x} =
        Set.range (fun i : {i : Fin (l + 1) // j < i} => a i.1) := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_range, Subtype.exists]
      constructor
      · rintro ⟨i, hi, rfl⟩
        exact ⟨i, Nat.lt_of_succ_le hi, rfl⟩
      · rintro ⟨i, hi, rfl⟩
        exact ⟨i, Nat.succ_le_of_lt hi, rfl⟩
    have hmem' : a j ∈ Submodule.span R
        (Set.range (fun i : {i : Fin (l + 1) // j < i} => a i.1)) := by
      change a j ∈ Ideal.span _ at hmem
      rw [hset] at hmem
      exact hmem
    rw [Submodule.mem_span_range_iff_exists_fun] at hmem'
    obtain ⟨f, hf⟩ := hmem'
    let c : Fin (l + 1) → R := fun i => if hi : j < i then f ⟨i, hi⟩ else 0
    refine ⟨j, c, ?_⟩
    rw [← hf]
    symm
    calc ∑ i ∈ Finset.univ.filter (fun i : Fin (l + 1) => j < i), c i * a i
        = ∑ i : {i : Fin (l + 1) // j < i}, c i.1 * a i.1 := by
          exact Finset.sum_subtype (Finset.univ.filter (fun i : Fin (l + 1) => j < i))
            (p := fun i : Fin (l + 1) => j < i) (fun x => by simp) (fun x => c x * a x)
      _ = ∑ i : {i : Fin (l + 1) // j < i}, f i • a i.1 := by
          refine Finset.sum_congr rfl fun i _ => ?_
          simp [c, i.2, smul_eq_mul]
  · intro htuple s
    by_contra hgt
    push Not at hgt
    have hstep : ∀ j : Fin (l + 1),
        ∃ x : R, x ∈ s ⟨l + 1 - j.val, by omega⟩ ∧ x ∉ s ⟨l - j.val, by omega⟩ := by
      intro j
      have hlt : s ⟨l - j.val, by omega⟩ < s ⟨l + 1 - j.val, by omega⟩ := by
        have h1 : (⟨l - j.val, by omega⟩ : Fin (s.length + 1)) <
            ⟨l + 1 - j.val, by omega⟩ := by
          simp only [Fin.lt_def]; omega
        exact s.strictMono h1
      exact SetLike.exists_of_lt hlt
    choose a ha_mem ha_nmem using hstep
    obtain ⟨j, c, hj⟩ := htuple a
    have hin : a j ∈ s ⟨l - j.val, by omega⟩ := by
      rw [hj]
      refine Submodule.sum_mem _ fun i hi => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      have hle : (⟨l + 1 - i.val, by omega⟩ : Fin (s.length + 1)) ≤
          ⟨l - j.val, by omega⟩ := by
        simp only [Fin.le_def]; omega
      exact Ideal.mul_mem_left _ (c i) (s.strictMono.monotone hle (ha_mem i))
    exact ha_nmem j hin

lemma maxIdeal_pow_eq_bot {R : Type} [CommRing R] [IsLocalRing R] (l : ℕ)
    (hlen : Module.length R R ≤ (l : ℕ∞)) :
    (IsLocalRing.maximalIdeal R) ^ l = ⊥ := by
  have hlt := (length_le_iff_ltSeries l).mp hlen
  have hnoeth : IsNoetherianRing R := isNoetherianRing_of_ltSeries_le l hlt
  by_contra hne
  let m := IsLocalRing.maximalIdeal R
  have hstrict : ∀ i < l, m ^ (i + 1) < m ^ i := by
    intro i hi
    have hle : m ^ (i + 1) ≤ m ^ i := Ideal.pow_le_pow_right (Nat.le_succ i)
    refine lt_of_le_of_ne hle fun heq => ?_
    have hsmul : m ^ i ≤ m • m ^ i := by
      rw [smul_eq_mul, ← pow_succ', heq]
    have hjac : m ≤ Ideal.jacobson ⊥ := by
      rw [IsLocalRing.jacobson_eq_maximalIdeal (⊥ : Ideal R) bot_ne_top]
    have hbot : m ^ i = ⊥ :=
      Submodule.eq_bot_of_le_smul_of_le_jacobson_bot m (m ^ i)
        (IsNoetherian.noetherian (m ^ i)) hsmul hjac
    have : m ^ l ≤ m ^ i := Ideal.pow_le_pow_right (Nat.le_of_lt hi)
    rw [hbot, le_bot_iff] at this
    exact hne this
  let s : LTSeries (Submodule R R) :=
    { length := l + 1
      toFun := fun idx => if idx.val = 0 then ⊥ else m ^ (l + 1 - idx.val)
      step := fun idx => by
        show (if idx.castSucc.val = 0 then ⊥ else m ^ (l + 1 - idx.castSucc.val)) <
             (if idx.succ.val = 0 then ⊥ else m ^ (l + 1 - idx.succ.val))
        by_cases h0 : idx.val = 0
        · have h1 : idx.succ.val = 1 := by simp [h0]
          have h2 : idx.castSucc.val = 0 := by simp [h0]
          rw [h1, h2]
          simp only [↓reduceIte, one_ne_zero, Nat.add_sub_cancel]
          exact bot_lt_iff_ne_bot.mpr hne
        · have h1 : idx.succ.val ≠ 0 := by simp
          have h2 : idx.castSucc.val ≠ 0 := by simpa using h0
          rw [if_neg h2, if_neg h1]
          have hsub : l + 1 - idx.castSucc.val = (l - idx.val) + 1 := by
            simp only [Fin.val_castSucc]; omega
          have hsub2 : l + 1 - idx.succ.val = l - idx.val := by
            simp only [Fin.val_succ]; omega
          rw [hsub, hsub2]
          exact hstrict (l - idx.val) (by omega) }
  have := hlt s
  simp [s] at this

lemma length_le_of_finrank {F R : Type} [Field F] [CommRing R] [Algebra F R]
    (l : ℕ) [Module.Finite F R] (h : Module.finrank F R ≤ l) :
    Module.length R R ≤ (l : ℕ∞) := by
  rw [length_le_iff_ltSeries]
  intro s
  let sF : LTSeries (Submodule F R) :=
    { length := s.length
      toFun := fun i => (s i).restrictScalars F
      step := fun i => by
        have hlt : s i.castSucc < s i.succ := s.step i
        show (s i.castSucc).restrictScalars F < (s i.succ).restrictScalars F
        refine lt_of_le_of_ne (fun x hx => hlt.le hx) fun heq => hlt.ne ?_
        ext x
        exact SetLike.ext_iff.mp heq x }
  have h1 : (sF.length : ℕ∞) ≤ Module.length F R := by
    rw [module_length_eq_iSup]
    exact le_iSup (fun t : LTSeries (Submodule F R) => (t.length : ℕ∞)) sF
  rw [Module.length_eq_rank, ← Module.finrank_eq_rank, map_natCast, Nat.cast_le] at h1
  exact le_trans h1 h

/-! ### TruncPoly structure -/

noncomputable def truncCoeff {K : Type} [Field K] {l : ℕ} (x : TruncPoly K l) (i : Fin l) : K :=
  Quotient.liftOn' x (fun p => p.coeff i.val) fun p q hpq => by
    rw [Submodule.quotientRel_def, Ideal.mem_span_singleton, Polynomial.X_pow_dvd_iff] at hpq
    have h0 := hpq i.val i.isLt
    rw [Polynomial.coeff_sub, sub_eq_zero] at h0
    exact h0

@[simp]
lemma truncCoeff_mk {K : Type} [Field K] {l : ℕ} (p : Polynomial K) (i : Fin l) :
    truncCoeff (Ideal.Quotient.mk _ p : TruncPoly K l) i = p.coeff i.val := rfl

noncomputable def truncMk {K : Type} [Field K] {l : ℕ} (c : Fin l → K) : TruncPoly K l :=
  Ideal.Quotient.mk _ (∑ i : Fin l, Polynomial.C (c i) * Polynomial.X ^ i.val)

noncomputable def truncPolyLinearEquiv (K : Type) [Field K] (l : ℕ) :
    TruncPoly K l ≃ₗ[K] (Fin l → K) where
  toFun := truncCoeff
  map_add' x y := by
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective y
    ext i
    have hadd : (Ideal.Quotient.mk (Ideal.span {(X : Polynomial K) ^ l}) p : TruncPoly K l) +
        Ideal.Quotient.mk _ q = Ideal.Quotient.mk _ (p + q) := (map_add _ p q).symm
    rw [hadd]
    change (p + q).coeff i.val = p.coeff i.val + q.coeff i.val
    exact Polynomial.coeff_add p q i.val
  map_smul' a x := by
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
    ext i
    change truncCoeff (Ideal.Quotient.mk _ (a • p)) i = a * p.coeff i.val
    rw [truncCoeff_mk, Polynomial.coeff_smul, smul_eq_mul]
  invFun := truncMk
  left_inv x := by
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
    change Ideal.Quotient.mk _ _ = Ideal.Quotient.mk _ p
    rw [Ideal.Quotient.eq, Ideal.mem_span_singleton, Polynomial.X_pow_dvd_iff]
    intro d hd
    rw [Polynomial.coeff_sub, Polynomial.finsetSum_coeff]
    have hsum : (∑ i : Fin l, (Polynomial.C (p.coeff i.val) * Polynomial.X ^ i.val).coeff d) =
        p.coeff d := by
      rw [Finset.sum_eq_single (⟨d, hd⟩ : Fin l)]
      · simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      · intro b _ hbd
        have hne : b.val ≠ d := fun h => hbd (Fin.ext h)
        simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hne.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    simpa [truncCoeff_mk] using sub_eq_zero.mpr hsum
  right_inv c := by
    ext i
    simp only [truncMk, truncCoeff_mk, Polynomial.finsetSum_coeff]
    rw [Finset.sum_eq_single i]
    · simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    · intro b _ hbi
      have hne : b.val ≠ i.val := fun h => hbi (Fin.ext h)
      simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hne.symm]
    · intro h; exact absurd (Finset.mem_univ _) h

lemma truncPoly_coeff_mul {K : Type} [Field K] {l : ℕ} (x y : TruncPoly K l) (r : Fin l) :
    truncCoeff (x * y) r =
      ∑ i : Fin l, ∑ j : Fin l,
        if i.val + j.val = r.val then truncCoeff x i * truncCoeff y j else 0 := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective y
  change (p * q).coeff r.val = _
  rw [Polynomial.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => p.coeff a * q.coeff b)]
  have hinner : ∀ i : Fin l,
      (∑ j : Fin l, if i.val + j.val = r.val then p.coeff i.val * q.coeff j.val else 0) =
      if i.val ≤ r.val then p.coeff i.val * q.coeff (r.val - i.val) else 0 := by
    intro i
    split_ifs with hi
    · rw [Finset.sum_eq_single (⟨r.val - i.val, by omega⟩ : Fin l)]
      · simp [Nat.add_sub_of_le hi]
      · intro j _ hj
        have : i.val + j.val ≠ r.val := fun heq => hj (Fin.ext (by
          show j.val = r.val - i.val; omega))
        simp [this]
      · intro h; exact absurd (Finset.mem_univ _) h
    · refine Finset.sum_eq_zero fun j _ => ?_
      have : i.val + j.val ≠ r.val := by omega
      simp [this]
  simp_rw [truncCoeff_mk, hinner]
  rw [← Finset.sum_filter]
  symm
  refine Finset.sum_nbij (fun i : Fin l => i.val) ?_ ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le hi)
  · intro i _ j _ hij; exact Fin.ext hij
  · intro n hn
    have hle : n ≤ r.val := Nat.le_of_lt_succ (Finset.mem_range.mp hn)
    exact ⟨⟨n, lt_of_le_of_lt hle r.isLt⟩, by
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]; exact hle, rfl⟩
  · intro _ _; rfl

lemma truncPoly_isUnit_iff {K : Type} [Field K] {l : ℕ} (hl : 1 ≤ l) (x : TruncPoly K l) :
    IsUnit x ↔ truncCoeff x ⟨0, hl⟩ ≠ 0 := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [truncCoeff_mk]
  constructor
  · rintro ⟨u, hu⟩ h0
    have h1 : (Ideal.Quotient.mk (Ideal.span {(X : Polynomial K) ^ l}) p : TruncPoly K l) *
        ↑u⁻¹ = 1 := by rw [← hu]; exact Units.mul_inv u
    obtain ⟨q, hq⟩ := Ideal.Quotient.mk_surjective (↑u⁻¹ : TruncPoly K l)
    rw [← hq, ← map_mul, ← map_one (Ideal.Quotient.mk _)] at h1
    rw [Ideal.Quotient.eq, Ideal.mem_span_singleton, Polynomial.X_pow_dvd_iff] at h1
    have := h1 0 hl
    simp [Polynomial.coeff_sub, Polynomial.coeff_mul, h0] at this
  · intro h0
    let c := p.coeff 0
    have hc0 : c ≠ 0 := h0
    let r : Polynomial K := C c⁻¹ * (C c - p)
    have hr0 : r.coeff 0 = 0 := by simp [r, c]
    have hXdvd : X ∣ r := by
      rw [Polynomial.X_dvd_iff]; exact hr0
    have hrpow :
        (Ideal.Quotient.mk (Ideal.span {(X : Polynomial K) ^ l}) r : TruncPoly K l) ^ l = 0 := by
      rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
      exact pow_dvd_pow_of_dvd hXdvd l
    let m := (Ideal.Quotient.mk (Ideal.span {(X : Polynomial K) ^ l}) r : TruncPoly K l)
    have hpm : (Ideal.Quotient.mk (Ideal.span {(X : Polynomial K) ^ l}) p : TruncPoly K l) =
        (Ideal.Quotient.mk _ (C c)) * (1 - m) := by
      change _ = Ideal.Quotient.mk _ (C c) * (Ideal.Quotient.mk _ 1 - Ideal.Quotient.mk _ r)
      rw [← map_sub, ← map_mul]
      congr 1
      simp only [r, mul_sub, mul_one, ← mul_assoc, ← C_mul, mul_inv_cancel₀ hc0, C_1, one_mul,
        sub_sub_cancel]
    have hgeom : (1 - m) * (∑ i ∈ Finset.range l, m ^ i) = 1 := by
      have := mul_geom_sum m l
      rw [hrpow, zero_sub] at this
      have h2 : (1 - m) * (∑ i ∈ Finset.range l, m ^ i) =
          -((m - 1) * (∑ i ∈ Finset.range l, m ^ i)) := by ring
      rw [h2, this, neg_neg]
    have hu1 : IsUnit (1 - m) := isUnit_of_mul_eq_one_comm _ _ hgeom
    have hu2 :
        IsUnit (Ideal.Quotient.mk (Ideal.span {(X : Polynomial K) ^ l}) (C c) :
          TruncPoly K l) := by
      refine isUnit_of_mul_eq_one_comm _ (Ideal.Quotient.mk _ (C c⁻¹)) ?_
      rw [← map_mul, ← C_mul, mul_inv_cancel₀ h0, C_1, map_one]
    rw [hpm]
    exact hu2.mul hu1

lemma truncPoly_inArtKL (k K : Type) [Field k] [Field K] [Algebra k K] (l : ℕ) (hl : 1 ≤ l) :
    InArtKL k l (TruncPoly K l) := by
  have hnt : Nontrivial (TruncPoly K l) := by
    refine ⟨⟨0, 1, fun h => ?_⟩⟩
    have h1 := congr_arg (fun z => truncCoeff z ⟨0, hl⟩) h
    have h0 : truncCoeff (0 : TruncPoly K l) ⟨0, hl⟩ = 0 := by
      change (0 : Polynomial K).coeff 0 = 0; simp
    have h1' : truncCoeff (1 : TruncPoly K l) ⟨0, hl⟩ = 1 := by
      change (1 : Polynomial K).coeff 0 = 1; simp
    rw [h0, h1'] at h1
    exact zero_ne_one h1
  have hloc : IsLocalRing (TruncPoly K l) := by
    refine IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun a => ?_
    rw [truncPoly_isUnit_iff hl, truncPoly_isUnit_iff hl]
    by_cases h0 : truncCoeff a ⟨0, hl⟩ = 0
    · right
      have hsub : truncCoeff (1 - a) ⟨0, hl⟩ = 1 - truncCoeff a ⟨0, hl⟩ := by
        have := (truncPolyLinearEquiv K l).map_sub 1 a
        have h1' : truncCoeff (1 : TruncPoly K l) ⟨0, hl⟩ = 1 := by
          change (1 : Polynomial K).coeff 0 = 1; simp
        simpa [truncPolyLinearEquiv, h1'] using congr_fun this ⟨0, hl⟩
      rw [hsub, h0, sub_zero]
      exact one_ne_zero
    · exact Or.inl h0
  have hfinM : Module.Finite K (TruncPoly K l) :=
    Module.Finite.equiv (truncPolyLinearEquiv K l).symm
  have hfin : Module.finrank K (TruncPoly K l) = l := by
    rw [LinearEquiv.finrank_eq (truncPolyLinearEquiv K l), Module.finrank_fin_fun]
  have hlen : Module.length (TruncPoly K l) (TruncPoly K l) ≤ (l : ℕ∞) :=
    length_le_of_finrank (F := K) l (le_of_eq hfin)
  have hart : IsArtinianRing (TruncPoly K l) :=
    isArtinianRing_of_ltSeries_le l ((length_le_iff_ltSeries l).mp hlen)
  exact ⟨hloc, hart, hlen⟩

/-! ### Section 2: Banach–Mazur intersection & `InArtKL` enforcement -/

lemma list_pairwise_snoc {α : Type*} {R : α → α → Prop} {l : List α} {a : α}
    (hl : l.Pairwise R) (ha : ∀ x ∈ l, R x a) : (l ++ [a]).Pairwise R := by
  rw [List.pairwise_append]
  exact ⟨hl, List.pairwise_singleton R a, fun x hx y hy => by
    simp only [List.mem_singleton] at hy; subst hy; exact ha x hx⟩

def interleavePref {k : Type}
    (σ τ : List (Set (RingLit k)) → Set (RingLit k))
    (p₀ : Set (RingLit k)) : ℕ → List (Set (RingLit k))
  | 0 => [p₀]
  | n + 1 =>
    let hist := interleavePref σ τ p₀ n
    if n % 2 = 0 then hist ++ [σ hist] else hist ++ [τ hist.tail]

lemma interleavePref_length {k : Type}
    (σ τ : List (Set (RingLit k)) → Set (RingLit k)) (p₀ : Set (RingLit k)) :
    ∀ n, (interleavePref σ τ p₀ n).length = n + 1
  | 0 => rfl
  | n + 1 => by
    simp only [interleavePref]
    split_ifs <;> simp [interleavePref_length σ τ p₀ n]

lemma play_against_two_strategies {k : Type} [Field k] {l : ℕ}
    {σ τ : List (Set (RingLit k)) → Set (RingLit k)}
    (hσ : IsLegalStrategy k l σ) (hτ : IsLegalStrategy k l τ)
    {p₀ : Set (RingLit k)} (hp₀ : IsCondition k l p₀) :
    ∃ play : ℕ → Set (RingLit k),
      play 0 = p₀ ∧
      IsLegalPlay k l play ∧
      FollowsExistsStrategy k σ play ∧
      IsLegalPlay k l (fun n => play (n + 1)) ∧
      FollowsExistsStrategy k τ (fun n => play (n + 1)) := by
  let pref := interleavePref σ τ p₀
  have hlen : ∀ n, (pref n).length = n + 1 := interleavePref_length σ τ p₀
  have hpref_eq : ∀ n (i : ℕ) (hi : i < n + 1),
      (pref n)[i]'(by rw [hlen]; exact hi) =
      (pref (n + 1))[i]'(by rw [hlen]; omega) := by
    intro n i hi
    simp only [pref, interleavePref]
    split_ifs <;> rw [List.getElem_append_left (by rw [interleavePref_length]; exact hi)]
  have hlegal : ∀ n, IsLegalPrefix k l (pref n) := by
    intro n
    induction n with
    | zero =>
      exact ⟨by simp [pref, interleavePref],
        fun p hp => by simp [pref, interleavePref] at hp; subst hp; exact hp₀,
        List.pairwise_singleton _ _⟩
    | succ n ih =>
      simp only [pref, interleavePref]
      split_ifs with heven
      · have hodd : (pref n).length % 2 = 1 := by rw [hlen]; omega
        obtain ⟨hc, hsub⟩ := hσ (pref n) ih hodd
        exact ⟨by simp, fun p hp => by
            rw [List.mem_append, List.mem_singleton] at hp
            rcases hp with hp | rfl
            · exact ih.2.1 p hp
            · exact hc,
          list_pairwise_snoc ih.2.2 hsub⟩
      · have hne_tail : (pref n).tail ≠ [] := by
          intro hnil
          have h1 := congr_arg List.length hnil
          rw [List.length_tail, hlen] at h1
          simp only [List.length_nil, Nat.add_sub_cancel] at h1
          omega
        have htail_pref : IsLegalPrefix k l (pref n).tail := by
          refine ⟨hne_tail, ?_, ?_⟩
          · intro p hp
            exact ih.2.1 p (List.mem_of_mem_tail hp)
          · cases hpn : pref n with
            | nil => exact absurd hpn ih.1
            | cons x xs =>
              rw [hpn] at ih
              exact (List.pairwise_cons.mp ih.2.2).2
        have hodd : (pref n).tail.length % 2 = 1 := by
          rw [List.length_tail, hlen, Nat.add_sub_cancel]
          omega
        obtain ⟨hc, hsub⟩ := hτ (pref n).tail htail_pref hodd
        have hsub_all : ∀ p ∈ pref n, p ⊆ τ (pref n).tail := by
          cases hpn : pref n with
          | nil => exact absurd hpn ih.1
          | cons a xs =>
            rw [hpn] at hsub hne_tail ih
            intro p hp
            rw [List.mem_cons] at hp
            rcases hp with rfl | hp
            · obtain ⟨y, ys, rfl⟩ := List.exists_cons_of_ne_nil (by simpa using hne_tail)
              have hxy : p ⊆ y := (List.pairwise_cons.mp ih.2.2).1 y List.mem_cons_self
              exact hxy.trans (hsub y (by simp))
            · exact hsub p (by simpa using hp)
        exact ⟨by simp, fun p hp => by
            rw [List.mem_append, List.mem_singleton] at hp
            rcases hp with hp | rfl
            · exact ih.2.1 p hp
            · exact hc,
          list_pairwise_snoc ih.2.2 hsub_all⟩
  let play : ℕ → Set (RingLit k) := fun n => (pref n)[n]'(by rw [hlen]; omega)
  have hplay_pref : ∀ n (i : ℕ) (hi : i ≤ n),
      (pref n)[i]'(by rw [hlen]; omega) = play i := by
    intro n i hi
    induction hi with
    | refl => rfl
    | @step m hi ih =>
      rw [← hpref_eq m i (Nat.lt_succ_of_le hi)]
      exact ih
  have hofFn : ∀ n, List.ofFn (fun i : Fin (n + 1) => play i.val) = pref n := by
    intro n
    apply List.ext_getElem
    · simp [hlen]
    · intro i hi1 hi2
      simp only [List.getElem_ofFn]
      exact (hplay_pref n i (by simp at hi1; omega)).symm
  have hplay_legal : IsLegalPlay k l play := by
    refine ⟨fun n => (hlegal n).2.1 (play n) (List.getElem_mem _), fun n => ?_⟩
    have hpw := List.pairwise_iff_getElem.mp (hlegal (n + 1)).2.2
    have := hpw n (n + 1) (by rw [hlen]; omega) (by rw [hlen]; omega) (Nat.lt_succ_self n)
    rwa [hplay_pref (n + 1) n (Nat.le_succ n), hplay_pref (n + 1) (n + 1) le_rfl] at this
  have hfol_σ : FollowsExistsStrategy k σ play := by
    intro n
    change (pref (2 * n + 1))[2 * n + 1]'(by rw [hlen]; omega) = _
    rw [hofFn (2 * n)]
    have hev : (2 * n) % 2 = 0 := Nat.mul_mod_right 2 n
    have hstep : pref (2 * n + 1) = pref (2 * n) ++ [σ (pref (2 * n))] := by
      simp [pref, interleavePref, hev]
    simp only [hstep]
    rw [List.getElem_append_right (by rw [hlen])]
    simp [hlen]
  have hfol_τ : FollowsExistsStrategy k τ (fun n => play (n + 1)) := by
    intro n
    change (pref (2 * n + 2))[2 * n + 2]'(by rw [hlen]; omega) = _
    have htail : List.ofFn (fun i : Fin (2 * n + 1) => play (i.val + 1)) =
        (pref (2 * n + 1)).tail := by
      apply List.ext_getElem
      · simp [hlen]
      · intro i hi1 hi2
        simp only [List.getElem_ofFn, List.getElem_tail]
        exact (hplay_pref (2 * n + 1) (i + 1) (by simp at hi1; omega)).symm
    rw [htail]
    have hstep : pref (2 * n + 2) = pref (2 * n + 1) ++ [τ (pref (2 * n + 1)).tail] := by
      simp [pref, interleavePref]
    simp only [hstep]
    rw [List.getElem_append_right (by rw [hlen])]
    simp [hlen]
  exact ⟨play, rfl, hplay_legal, hfol_σ,
    ⟨fun n => hplay_legal.1 (n + 1), fun n => hplay_legal.2 (n + 1)⟩, hfol_τ⟩

lemma compilesTo_iso {k : Type} [Field k] {D : Set (RingLit k)}
    {M₁ M₂ : Type} [CommRing M₁] [CommRing M₂] [Algebra k M₁] [Algebra k M₂]
    (h₁ : CompilesTo k D M₁) (h₂ : CompilesTo k D M₂) : Nonempty (M₁ ≃ₐ[k] M₂) := by
  obtain ⟨α₁, hsurj₁, hd₁⟩ := h₁
  obtain ⟨α₂, hsurj₂, hd₂⟩ := h₂
  have hiff : ∀ t₁ t₂ : RingTerm k, t₁.eval α₁ = t₂.eval α₁ ↔ t₁.eval α₂ = t₂.eval α₂ := by
    intro t₁ t₂
    have e1 := hd₁ (.eq t₁ t₂)
    have e2 := hd₂ (.eq t₁ t₂)
    simpa [RingLit.Holds] using e1.symm.trans e2
  let pick : M₁ → ℕ := fun x => Classical.choose (hsurj₁ x)
  have hpick : ∀ x, α₁ (pick x) = x := fun x => Classical.choose_spec (hsurj₁ x)
  let toFun : M₁ → M₂ := fun x => α₂ (pick x)
  have hto : ∀ n, toFun (α₁ n) = α₂ n := by
    intro n
    exact (hiff (.witness (pick (α₁ n))) (.witness n)).mp (hpick (α₁ n))
  refine ⟨AlgEquiv.ofBijective
    { toFun := toFun
      map_one' := by
        obtain ⟨n, hn⟩ := hsurj₁ 1
        rw [← hn, hto n]
        exact (hiff (.witness n) .one).mp hn
      map_mul' := fun x y => by
        obtain ⟨n, rfl⟩ := hsurj₁ x
        obtain ⟨m, rfl⟩ := hsurj₁ y
        obtain ⟨r, hr⟩ := hsurj₁ (α₁ n * α₁ m)
        rw [← hr, hto r, hto n, hto m]
        exact (hiff (.witness r) (.mul (.witness n) (.witness m))).mp hr
      map_zero' := by
        obtain ⟨n, hn⟩ := hsurj₁ 0
        rw [← hn, hto n]
        exact (hiff (.witness n) .zero).mp hn
      map_add' := fun x y => by
        obtain ⟨n, rfl⟩ := hsurj₁ x
        obtain ⟨m, rfl⟩ := hsurj₁ y
        obtain ⟨r, hr⟩ := hsurj₁ (α₁ n + α₁ m)
        rw [← hr, hto r, hto n, hto m]
        exact (hiff (.witness r) (.add (.witness n) (.witness m))).mp hr
      commutes' := fun a => by
        obtain ⟨n, hn⟩ := hsurj₁ (algebraMap k M₁ a)
        rw [← hn, hto n]
        exact (hiff (.witness n) (.const a)).mp hn }
    ⟨?_, ?_⟩⟩
  · intro x y hxy
    obtain ⟨n, rfl⟩ := hsurj₁ x
    obtain ⟨m, rfl⟩ := hsurj₁ y
    simp only [AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk] at hxy
    rw [hto n, hto m] at hxy
    exact (hiff (.witness n) (.witness m)).mpr hxy
  · intro y
    obtain ⟨n, rfl⟩ := hsurj₂ y
    exact ⟨α₁ n, hto n⟩

lemma enforceable_unique {k : Type} [Field k] {l : ℕ} (hl : 1 ≤ l)
    {M₁ M₂ : Type} [CommRing M₁] [CommRing M₂] [Algebra k M₁] [Algebra k M₂]
    (h₁ : IsEnforceableModel k l M₁) (h₂ : IsEnforceableModel k l M₂) :
    Nonempty (M₁ ≃ₐ[k] M₂) := by
  obtain ⟨σ₁, hσ₁, hw₁⟩ := h₁
  obtain ⟨σ₂, hσ₂, hw₂⟩ := h₂
  have hp₀ : IsCondition k l ∅ :=
    ⟨Set.finite_empty, TruncPoly k l, inferInstance, inferInstance, fun _ => 0,
      truncPoly_inArtKL k k l hl, fun _ h => False.elim h⟩
  obtain ⟨play, _, hleg, hfol₁, hleg', hfol₂⟩ := play_against_two_strategies hσ₁ hσ₂ hp₀
  have h1 := hw₁ play hleg hfol₁
  have h2 := hw₂ (fun n => play (n + 1)) hleg' hfol₂
  have hunion : (⋃ n, play (n + 1)) = (⋃ n, play n) := by
    ext φ
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨n, hn⟩; exact ⟨n + 1, hn⟩
    · rintro ⟨n, hn⟩
      cases n with
      | zero => exact ⟨0, hleg.2 0 hn⟩
      | succ n => exact ⟨n, hn⟩
  rw [hunion] at h2
  exact compilesTo_iso h1 h2

lemma getLastD_mem_of_ne_nil {α : Type*} {l : List α} (hl : l ≠ []) (d : α) :
    l.getLastD d ∈ l := by
  cases l using List.reverseRecOn with
  | nil => exact absurd rfl hl
  | append_singleton xs a => simp

lemma mem_subset_getLastD {α : Type*} {l : List (Set α)} (hl : l ≠ [])
    (hpw : l.Pairwise (· ⊆ ·)) (d : Set α) :
    ∀ p ∈ l, p ⊆ l.getLastD d := by
  cases l using List.reverseRecOn with
  | nil => exact absurd rfl hl
  | append_singleton xs a =>
    intro p hp
    simp only [List.getLastD_concat]
    rw [List.mem_append, List.mem_singleton] at hp
    rcases hp with hp | rfl
    · rw [List.pairwise_append] at hpw
      exact hpw.2.2 p hp a (List.mem_singleton_self a)
    · exact Set.Subset.rfl

lemma enforceable_satisfies_condition {k : Type} [Field k] {l : ℕ}
    {M : Type} [CommRing M] [Algebra k M]
    (hM : IsEnforceableModel k l M) {p₀ : Set (RingLit k)} (hp₀ : IsCondition k l p₀) :
    ∃ α : ℕ → M, ∀ φ ∈ p₀, φ.Holds α := by
  obtain ⟨σ, hσ, hw⟩ := hM
  let τ_id : List (Set (RingLit k)) → Set (RingLit k) := fun hist => hist.getLastD ∅
  have hτ : IsLegalStrategy k l τ_id := by
    intro hist hpref _
    exact ⟨hpref.2.1 _ (getLastD_mem_of_ne_nil hpref.1 ∅),
      mem_subset_getLastD hpref.1 hpref.2.2 ∅⟩
  obtain ⟨play, h0, hleg, hfol, _, _⟩ := play_against_two_strategies hσ hτ hp₀
  obtain ⟨α, _, hdiag⟩ := hw play hleg hfol
  refine ⟨α, fun φ hφ => (hdiag φ).mp ?_⟩
  exact Set.mem_iUnion.mpr ⟨0, h0.symm ▸ hφ⟩

lemma enforceable_inArtKL {k : Type} [Field k] [Countable k] {l : ℕ} (hl : 1 ≤ l)
    {M : Type} [CommRing M] [Algebra k M]
    (hM : IsEnforceableModel k l M) : InArtKL k l M := by
  classical
  have hex_surj : ∃ f : ℕ → (Fin (l + 1) → ℕ), Function.Surjective f :=
    exists_surjective_nat (Fin (l + 1) → ℕ)
  let encTuple : ℕ → (Fin (l + 1) → ℕ) := hex_surj.choose
  have hsurjTuple : Function.Surjective encTuple := hex_surj.choose_spec
  let τ_art : List (Set (RingLit k)) → Set (RingLit k) := fun hist =>
    let p := hist.getLastD ∅
    if hp : IsCondition k l p then
      let R := hp.2.choose
      let _ : CommRing R := hp.2.choose_spec.choose
      let _ : Algebra k R := hp.2.choose_spec.choose_spec.choose
      let α : ℕ → R := hp.2.choose_spec.choose_spec.choose_spec.choose
      let hR : InArtKL k l R := hp.2.choose_spec.choose_spec.choose_spec.choose_spec.1
      let N := freshBound p hp.1
      let stepIdx := hist.length / 2
      if stepIdx = 0 then
        p ∪ {.ne .one .zero}
      else if stepIdx % 2 = 1 then
        let m := stepIdx / 2
        let w := max N (m + 1)
        if IsUnit (α m) then
          p ∪ {.eq (.mul (.witness m) (.witness w)) .one}
        else
          p ∪ {.eq (.mul (termSub .one (.witness m)) (.witness w)) .one}
      else
        let tup := encTuple (stepIdx / 2 - 1)
        let wBase := max N (Finset.univ.sup tup + 1)
        have hlen := (length_le_iff_forall_tuple l).mp hR.2.2 (fun i => α (tup i))
        let j := hlen.choose
        let ts : List (RingTerm k) :=
          (Finset.univ.filter (fun i : Fin (l + 1) => j < i)).toList.map
            (fun i => .mul (.witness (wBase + i.val)) (.witness (tup i)))
        p ∪ {.eq (.witness (tup j)) (termSum ts)}
    else p
  have hτ : IsLegalStrategy k l τ_art := by
    intro hist hpref _
    have hp_mem : hist.getLastD ∅ ∈ hist := getLastD_mem_of_ne_nil hpref.1 ∅
    have hp : IsCondition k l (hist.getLastD ∅) := hpref.2.1 _ hp_mem
    have hsub_p : ∀ q ∈ hist, q ⊆ hist.getLastD ∅ :=
      mem_subset_getLastD hpref.1 hpref.2.2 ∅
    have hcond_ext : ∀ (φ : RingLit k),
        (∃ (R : Type) (_ : CommRing R) (_ : Algebra k R) (β : ℕ → R),
          InArtKL k l R ∧ (∀ ψ ∈ hist.getLastD ∅, ψ.Holds β) ∧ φ.Holds β) →
        IsCondition k l (hist.getLastD ∅ ∪ {φ}) ∧ ∀ q ∈ hist, q ⊆ hist.getLastD ∅ ∪ {φ} := by
      intro φ ⟨R, hCR, hAlg, β, hR, hpβ, hφβ⟩
      refine ⟨⟨hp.1.union (Set.finite_singleton φ), R, hCR, hAlg, β, hR, ?_⟩,
        fun q hq => (hsub_p q hq).trans Set.subset_union_left⟩
      intro ψ hψ
      rcases hψ with hψ | rfl
      · exact hpβ ψ hψ
      · exact hφβ
    dsimp only [τ_art]
    rw [dif_pos hp]
    set p := hist.getLastD ∅
    set R := hp.2.choose
    let _ : CommRing R := hp.2.choose_spec.choose
    let _ : Algebra k R := hp.2.choose_spec.choose_spec.choose
    set α : ℕ → R := hp.2.choose_spec.choose_spec.choose_spec.choose
    have hR : InArtKL k l R := hp.2.choose_spec.choose_spec.choose_spec.choose_spec.1
    have hα : ∀ ψ ∈ p, ψ.Holds α := hp.2.choose_spec.choose_spec.choose_spec.choose_spec.2
    set N := freshBound p hp.1
    by_cases h0 : hist.length / 2 = 0
    · rw [if_pos h0]
      refine hcond_ext _ ⟨R, inferInstance, inferInstance, α, hR, hα, ?_⟩
      have := hR.1
      simp [RingLit.Holds, RingTerm.eval]
    · rw [if_neg h0]
      by_cases h1 : hist.length / 2 % 2 = 1
      · rw [if_pos h1]
        set m := hist.length / 2 / 2
        set w := max N (m + 1)
        have hm_ne_w : m ≠ w := by omega
        by_cases hu : IsUnit (α m)
        · rw [if_pos hu]
          obtain ⟨u, hu'⟩ := hu
          let β : ℕ → R := fun i => if i = w then ↑u⁻¹ else α i
          refine hcond_ext _ ⟨R, inferInstance, inferInstance, β, hR, ?_, ?_⟩
          · intro ψ hψ
            refine (holds_congr ψ fun i hi => ?_).mpr (hα ψ hψ)
            have hlt := lt_freshBound hp.1 hψ hi
            simp [β, show i ≠ w by omega]
          · simp [RingLit.Holds, RingTerm.eval, β, hm_ne_w, hu']
        · rw [if_neg hu]
          have hloc := hR.1
          have hu1 : IsUnit (1 - α m) :=
            (IsLocalRing.isUnit_or_isUnit_one_sub_self (α m)).resolve_left hu
          obtain ⟨u, hu'⟩ := hu1
          let β : ℕ → R := fun i => if i = w then ↑u⁻¹ else α i
          refine hcond_ext _ ⟨R, inferInstance, inferInstance, β, hR, ?_, ?_⟩
          · intro ψ hψ
            refine (holds_congr ψ fun i hi => ?_).mpr (hα ψ hψ)
            have hlt := lt_freshBound hp.1 hψ hi
            simp [β, show i ≠ w by omega]
          · simp [RingLit.Holds, eval_termSub, RingTerm.eval, β, hm_ne_w, hu']
      · rw [if_neg h1]
        set tup := encTuple (hist.length / 2 / 2 - 1)
        set wBase := max N (Finset.univ.sup tup + 1)
        have hlen := (length_le_iff_forall_tuple l).mp hR.2.2 (fun i => α (tup i))
        set j := hlen.choose
        obtain ⟨c, hc⟩ := hlen.choose_spec
        let β : ℕ → R := fun i =>
          if h : wBase ≤ i ∧ i < wBase + (l + 1) then c ⟨i - wBase, by omega⟩ else α i
        have htup_lt : ∀ i : Fin (l + 1), tup i < wBase := fun i =>
          lt_of_lt_of_le (Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_univ i))) (le_max_right _ _)
        refine hcond_ext _ ⟨R, inferInstance, inferInstance, β, hR, ?_, ?_⟩
        · intro ψ hψ
          refine (holds_congr ψ fun i hi => ?_).mpr (hα ψ hψ)
          have hlt := lt_freshBound hp.1 hψ hi
          have : ¬ (wBase ≤ i ∧ i < wBase + (l + 1)) := by omega
          simp [β, this]
        · simp only [RingLit.Holds, RingTerm.eval, eval_termSum]
          have hβj : β (tup j) = α (tup j) := by
            have := htup_lt j
            simp [β, show ¬ (wBase ≤ tup j ∧ tup j < wBase + (l + 1)) by omega]
          rw [hβj, hc, List.map_map]
          have hsum_list :
              ((Finset.univ.filter (fun i : Fin (l + 1) => j < i)).toList.map
                (RingTerm.eval (k := k) β ∘
                  fun i => .mul (.witness (wBase + i.val)) (.witness (tup i)))).sum =
              ∑ i ∈ Finset.univ.filter (fun i : Fin (l + 1) => j < i), c i * α (tup i) := by
            rw [list_sum_map_toList]
            refine Finset.sum_congr rfl fun i _ => ?_
            have h1' : wBase ≤ wBase + i.val ∧ wBase + i.val < wBase + (l + 1) := by omega
            have h2' : ¬ (wBase ≤ tup i ∧ tup i < wBase + (l + 1)) := by
              have := htup_lt i; omega
            simp [Function.comp, RingTerm.eval, β, h1', h2']
          exact hsum_list.symm
  -- Play σ against τ_art
  obtain ⟨σ, hσ, hw⟩ := hM
  have hp₀ : IsCondition k l ∅ :=
    ⟨Set.finite_empty, TruncPoly k l, inferInstance, inferInstance, fun _ => 0,
      truncPoly_inArtKL k k l hl, fun _ h => False.elim h⟩
  obtain ⟨play, _, hleg, hfol_σ, hleg', hfol_τ⟩ := play_against_two_strategies hσ hτ hp₀
  obtain ⟨αM, hsurjM, hdiagM⟩ := hw play hleg hfol_σ
  have hmem_play : ∀ n φ, φ ∈ play (2 * n + 2) → φ.Holds αM := fun n φ hφ =>
    (hdiagM φ).mp (Set.mem_iUnion.mpr ⟨2 * n + 2, hφ⟩)
  -- 1. Nontrivial M
  have hnt : Nontrivial M := by
    set hist := List.ofFn (fun i : Fin 1 => play (i.val + 1))
    have hs0 : play 2 = τ_art hist := hfol_τ 0
    have hlast : hist.getLastD ∅ = play 1 := getLastD_ofFn (fun j => play (j + 1)) 0 ∅
    have hp1 : IsCondition k l (play 1) := hleg.1 1
    have hne : RingLit.ne (.one : RingTerm k) .zero ∈ play 2 := by
      rw [hs0]
      dsimp only [τ_art]
      rw [hlast, dif_pos hp1]
      have hlen0 : hist.length / 2 = 0 := by simp [hist]
      simp [hlen0]
    have hholds := hmem_play 0 _ hne
    simp only [RingLit.Holds, RingTerm.eval] at hholds
    exact ⟨⟨1, 0, hholds⟩⟩
  -- 2. IsLocalRing M
  have hloc : IsLocalRing M := by
    refine IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun x => ?_
    obtain ⟨m, rfl⟩ := hsurjM x
    let n := 2 * m + 1
    set hist := List.ofFn (fun i : Fin (2 * n + 1) => play (i.val + 1))
    have hsn : play (2 * n + 2) = τ_art hist := hfol_τ n
    have hlast : hist.getLastD ∅ = play (2 * n + 1) :=
      getLastD_ofFn (fun j => play (j + 1)) (2 * n) ∅
    have hpn : IsCondition k l (play (2 * n + 1)) := hleg.1 (2 * n + 1)
    have hlen_n : hist.length / 2 = n := by simp [hist]; omega
    have hn0 : n ≠ 0 := by omega
    have hn1 : n % 2 = 1 := by omega
    have hnm : n / 2 = m := by omega
    set N := freshBound (play (2 * n + 1)) hpn.1
    set w := max N (m + 1)
    have hdisj : RingLit.eq (.mul (.witness m) (.witness w)) .one ∈ play (2 * n + 2) ∨
        RingLit.eq (.mul (termSub .one (.witness m)) (.witness w)) .one ∈ play (2 * n + 2) := by
      rw [hsn]
      dsimp only [τ_art]
      rw [hlast, dif_pos hpn, hlen_n, if_neg hn0, if_pos hn1, hnm]
      split_ifs <;> simp [w, N]
    rcases hdisj with h1 | h2
    · left
      have hh := hmem_play n _ h1
      simp only [RingLit.Holds, RingTerm.eval] at hh
      exact isUnit_of_mul_eq_one_comm _ _ hh
    · right
      have hh := hmem_play n _ h2
      simp only [RingLit.Holds, eval_termSub, RingTerm.eval] at hh
      exact isUnit_of_mul_eq_one_comm _ _ hh
  -- 3. Module.length M M ≤ l
  have hlenM : Module.length M M ≤ (l : ℕ∞) := by
    rw [length_le_iff_forall_tuple]
    intro a
    choose tup htup using fun i => hsurjM (a i)
    obtain ⟨t, ht⟩ := hsurjTuple tup
    let n := 2 * (t + 1)
    set hist := List.ofFn (fun i : Fin (2 * n + 1) => play (i.val + 1))
    have hsn : play (2 * n + 2) = τ_art hist := hfol_τ n
    have hlast : hist.getLastD ∅ = play (2 * n + 1) :=
      getLastD_ofFn (fun j => play (j + 1)) (2 * n) ∅
    have hpn : IsCondition k l (play (2 * n + 1)) := hleg.1 (2 * n + 1)
    have hlen_n : hist.length / 2 = n := by simp [hist]; omega
    have hn0 : n ≠ 0 := by omega
    have hn1 : ¬ (n % 2 = 1) := by omega
    have hnt' : n / 2 - 1 = t := by omega
    have hex : ∃ (j : Fin (l + 1)) (wBase : ℕ),
        RingLit.eq (.witness (tup j))
          (termSum ((Finset.univ.filter (fun i : Fin (l + 1) => j < i)).toList.map
            (fun i => .mul (.witness (wBase + i.val)) (.witness (tup i))))) ∈ play (2 * n + 2) := by
      rw [hsn]
      dsimp only [τ_art]
      rw [hlast, dif_pos hpn, hlen_n, if_neg hn0, if_neg hn1, hnt', ht]
      exact ⟨_, _, Set.mem_union_right _ (Set.mem_singleton _)⟩
    obtain ⟨j, wBase, hmem⟩ := hex
    have hh := hmem_play n _ hmem
    simp only [RingLit.Holds, RingTerm.eval, eval_termSum, List.map_map] at hh
    refine ⟨j, fun i => αM (wBase + i.val), ?_⟩
    rw [← htup j, hh, list_sum_map_toList]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [Function.comp, RingTerm.eval, htup i]
  have hart : IsArtinianRing M :=
    isArtinianRing_of_ltSeries_le l ((length_le_iff_ltSeries l).mp hlenM)
  exact ⟨hloc, hart, hlenM⟩

/-! ### Section 3: Impossibility for `l ≥ 4` and for `l ∈ {2, 3}` with `¬ PerfectField k` -/

/-- Explicit 4-dimensional commutative `k`-algebra `k[x, y] / (x², y²)`. -/
structure AlgR4 (k : Type) where
  a : k
  b : k
  c : k
  d : k

namespace AlgR4

lemma ext_iff {k : Type} {u v : AlgR4 k} :
    u = v ↔ u.a = v.a ∧ u.b = v.b ∧ u.c = v.c ∧ u.d = v.d := by
  cases u; cases v; simp

lemma ext {k : Type} {u v : AlgR4 k} (ha : u.a = v.a) (hb : u.b = v.b)
    (hc : u.c = v.c) (hd : u.d = v.d) :
    u = v := ext_iff.mpr ⟨ha, hb, hc, hd⟩

variable {k : Type} [Field k]

instance : Zero (AlgR4 k) := ⟨⟨0, 0, 0, 0⟩⟩
instance : One (AlgR4 k) := ⟨⟨1, 0, 0, 0⟩⟩
instance : Add (AlgR4 k) := ⟨fun u v => ⟨u.a + v.a, u.b + v.b, u.c + v.c, u.d + v.d⟩⟩
instance : Neg (AlgR4 k) := ⟨fun u => ⟨-u.a, -u.b, -u.c, -u.d⟩⟩
instance : Sub (AlgR4 k) := ⟨fun u v => ⟨u.a - v.a, u.b - v.b, u.c - v.c, u.d - v.d⟩⟩
instance : Mul (AlgR4 k) :=
  ⟨fun u v => ⟨u.a * v.a, u.a * v.b + u.b * v.a, u.a * v.c + u.c * v.a,
    u.a * v.d + u.b * v.c + u.c * v.b + u.d * v.a⟩⟩
instance : SMul ℕ (AlgR4 k) := ⟨fun n u => ⟨n • u.a, n • u.b, n • u.c, n • u.d⟩⟩
instance : SMul ℤ (AlgR4 k) := ⟨fun n u => ⟨n • u.a, n • u.b, n • u.c, n • u.d⟩⟩
instance : SMul k (AlgR4 k) := ⟨fun s u => ⟨s * u.a, s * u.b, s * u.c, s * u.d⟩⟩
instance : NatCast (AlgR4 k) := ⟨fun n => ⟨n, 0, 0, 0⟩⟩
instance : IntCast (AlgR4 k) := ⟨fun n => ⟨n, 0, 0, 0⟩⟩

@[simp] lemma zero_a : (0 : AlgR4 k).a = 0 := rfl
@[simp] lemma zero_b : (0 : AlgR4 k).b = 0 := rfl
@[simp] lemma zero_c : (0 : AlgR4 k).c = 0 := rfl
@[simp] lemma zero_d : (0 : AlgR4 k).d = 0 := rfl
@[simp] lemma one_a : (1 : AlgR4 k).a = 1 := rfl
@[simp] lemma one_b : (1 : AlgR4 k).b = 0 := rfl
@[simp] lemma one_c : (1 : AlgR4 k).c = 0 := rfl
@[simp] lemma one_d : (1 : AlgR4 k).d = 0 := rfl
@[simp] lemma add_a (u v : AlgR4 k) : (u + v).a = u.a + v.a := rfl
@[simp] lemma add_b (u v : AlgR4 k) : (u + v).b = u.b + v.b := rfl
@[simp] lemma add_c (u v : AlgR4 k) : (u + v).c = u.c + v.c := rfl
@[simp] lemma add_d (u v : AlgR4 k) : (u + v).d = u.d + v.d := rfl
@[simp] lemma neg_a (u : AlgR4 k) : (-u).a = -u.a := rfl
@[simp] lemma neg_b (u : AlgR4 k) : (-u).b = -u.b := rfl
@[simp] lemma neg_c (u : AlgR4 k) : (-u).c = -u.c := rfl
@[simp] lemma neg_d (u : AlgR4 k) : (-u).d = -u.d := rfl
@[simp] lemma sub_a (u v : AlgR4 k) : (u - v).a = u.a - v.a := rfl
@[simp] lemma sub_b (u v : AlgR4 k) : (u - v).b = u.b - v.b := rfl
@[simp] lemma sub_c (u v : AlgR4 k) : (u - v).c = u.c - v.c := rfl
@[simp] lemma sub_d (u v : AlgR4 k) : (u - v).d = u.d - v.d := rfl
@[simp] lemma mul_a (u v : AlgR4 k) : (u * v).a = u.a * v.a := rfl
@[simp] lemma mul_b (u v : AlgR4 k) : (u * v).b = u.a * v.b + u.b * v.a := rfl
@[simp] lemma mul_c (u v : AlgR4 k) : (u * v).c = u.a * v.c + u.c * v.a := rfl
@[simp] lemma mul_d (u v : AlgR4 k) :
    (u * v).d = u.a * v.d + u.b * v.c + u.c * v.b + u.d * v.a := rfl
@[simp] lemma smul_a (s : k) (u : AlgR4 k) : (s • u).a = s * u.a := rfl
@[simp] lemma smul_b (s : k) (u : AlgR4 k) : (s • u).b = s * u.b := rfl
@[simp] lemma smul_c (s : k) (u : AlgR4 k) : (s • u).c = s * u.c := rfl
@[simp] lemma smul_d (s : k) (u : AlgR4 k) : (s • u).d = s * u.d := rfl

instance : CommRing (AlgR4 k) where
  add_assoc u v w :=
    AlgR4.ext (add_assoc _ _ _) (add_assoc _ _ _) (add_assoc _ _ _) (add_assoc _ _ _)
  zero_add u := AlgR4.ext (zero_add _) (zero_add _) (zero_add _) (zero_add _)
  add_zero u := AlgR4.ext (add_zero _) (add_zero _) (add_zero _) (add_zero _)
  nsmul := (· • ·)
  nsmul_zero u := AlgR4.ext (zero_nsmul _) (zero_nsmul _) (zero_nsmul _) (zero_nsmul _)
  nsmul_succ n u := AlgR4.ext (succ_nsmul _ _) (succ_nsmul _ _) (succ_nsmul _ _) (succ_nsmul _ _)
  zsmul := (· • ·)
  zsmul_zero' u := AlgR4.ext (zero_zsmul _) (zero_zsmul _) (zero_zsmul _) (zero_zsmul _)
  zsmul_succ' n u := AlgR4.ext
    (by change (↑(n + 1) : ℤ) • u.a = (↑n : ℤ) • u.a + u.a
        rw [Nat.cast_add, Nat.cast_one, add_zsmul, one_zsmul])
    (by change (↑(n + 1) : ℤ) • u.b = (↑n : ℤ) • u.b + u.b
        rw [Nat.cast_add, Nat.cast_one, add_zsmul, one_zsmul])
    (by change (↑(n + 1) : ℤ) • u.c = (↑n : ℤ) • u.c + u.c
        rw [Nat.cast_add, Nat.cast_one, add_zsmul, one_zsmul])
    (by change (↑(n + 1) : ℤ) • u.d = (↑n : ℤ) • u.d + u.d
        rw [Nat.cast_add, Nat.cast_one, add_zsmul, one_zsmul])
  zsmul_neg' n u := AlgR4.ext
    (by change (Int.negSucc n) • u.a = -((↑(n + 1) : ℤ) • u.a)
        rw [Int.negSucc_eq, neg_zsmul, Nat.cast_add, Nat.cast_one])
    (by change (Int.negSucc n) • u.b = -((↑(n + 1) : ℤ) • u.b)
        rw [Int.negSucc_eq, neg_zsmul, Nat.cast_add, Nat.cast_one])
    (by change (Int.negSucc n) • u.c = -((↑(n + 1) : ℤ) • u.c)
        rw [Int.negSucc_eq, neg_zsmul, Nat.cast_add, Nat.cast_one])
    (by change (Int.negSucc n) • u.d = -((↑(n + 1) : ℤ) • u.d)
        rw [Int.negSucc_eq, neg_zsmul, Nat.cast_add, Nat.cast_one])
  neg_add_cancel u :=
    AlgR4.ext (neg_add_cancel _) (neg_add_cancel _) (neg_add_cancel _) (neg_add_cancel _)
  add_comm u v := AlgR4.ext (add_comm _ _) (add_comm _ _) (add_comm _ _) (add_comm _ _)
  mul_assoc u v w := AlgR4.ext (by simp; ring) (by simp; ring) (by simp; ring) (by simp; ring)
  one_mul u := AlgR4.ext (by simp) (by simp) (by simp) (by simp)
  mul_one u := AlgR4.ext (by simp) (by simp) (by simp) (by simp)
  left_distrib u v w := AlgR4.ext (by simp; ring) (by simp; ring) (by simp; ring) (by simp; ring)
  right_distrib u v w := AlgR4.ext (by simp; ring) (by simp; ring) (by simp; ring) (by simp; ring)
  zero_mul u := AlgR4.ext (by simp) (by simp) (by simp) (by simp)
  mul_zero u := AlgR4.ext (by simp) (by simp) (by simp) (by simp)
  mul_comm u v := AlgR4.ext (by simp; ring) (by simp; ring) (by simp; ring) (by simp; ring)
  natCast_zero := AlgR4.ext (by change (0 : ℕ) = (0 : k); simp) rfl rfl rfl
  natCast_succ n := AlgR4.ext (by change ((n + 1 : ℕ) : k) = (n : k) + 1; simp)
    (by change (0 : k) = 0 + 0; simp) (by change (0 : k) = 0 + 0; simp)
    (by change (0 : k) = 0 + 0; simp)
  intCast_ofNat n := AlgR4.ext (by change ((n : ℤ) : k) = (n : k); simp) rfl rfl rfl
  intCast_negSucc n := AlgR4.ext
    (by change ((Int.negSucc n : ℤ) : k) = -(((n + 1 : ℕ) : k)); simp)
    (by change (0 : k) = -(0 : k); simp) (by change (0 : k) = -(0 : k); simp)
    (by change (0 : k) = -(0 : k); simp)
  sub_eq_add_neg u v := AlgR4.ext (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)
    (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)

instance : Module k (AlgR4 k) where
  one_smul _u := AlgR4.ext (one_mul _) (one_mul _) (one_mul _) (one_mul _)
  mul_smul _r _s _u := AlgR4.ext (mul_assoc _ _ _) (mul_assoc _ _ _)
    (mul_assoc _ _ _) (mul_assoc _ _ _)
  smul_zero _r := AlgR4.ext (mul_zero _) (mul_zero _) (mul_zero _) (mul_zero _)
  smul_add _r _u _v := AlgR4.ext (mul_add _ _ _) (mul_add _ _ _)
    (mul_add _ _ _) (mul_add _ _ _)
  add_smul _r _s _u := AlgR4.ext (add_mul _ _ _) (add_mul _ _ _)
    (add_mul _ _ _) (add_mul _ _ _)
  zero_smul _u := AlgR4.ext (zero_mul _) (zero_mul _) (zero_mul _) (zero_mul _)

instance : Algebra k (AlgR4 k) :=
  Algebra.ofModule
    (fun _r _u _v => AlgR4.ext (by simp; ring) (by simp; ring) (by simp; ring) (by simp; ring))
    (fun _r _u _v => AlgR4.ext (by simp; ring) (by simp; ring) (by simp; ring) (by simp; ring))

def linEquiv (k : Type) [Field k] : AlgR4 k ≃ₗ[k] (Fin 4 → k) where
  toFun u i := match i with | 0 => u.a | 1 => u.b | 2 => u.c | 3 => u.d
  map_add' u v := by ext i; fin_cases i <;> rfl
  map_smul' r u := by ext i; fin_cases i <;> simp
  invFun f := ⟨f 0, f 1, f 2, f 3⟩
  left_inv u := AlgR4.ext rfl rfl rfl rfl
  right_inv f := by ext i; fin_cases i <;> rfl

lemma isUnit_of_a_ne_zero {u : AlgR4 k} (ha : u.a ≠ 0) : IsUnit u := by
  let invA := u.a⁻¹
  let v : AlgR4 k :=
    ⟨invA, -u.b * invA ^ 2, -u.c * invA ^ 2,
      (2 * u.b * u.c * invA - u.d) * invA ^ 2⟩
  refine isUnit_of_mul_eq_one_comm u v ?_
  apply AlgR4.ext
  · simp [v, invA, mul_inv_cancel₀ ha]
  · simp [v, invA]; field_simp [ha]; ring
  · simp [v, invA]; field_simp [ha]; ring
  · simp [v, invA]; field_simp [ha]; ring

lemma inArtKL (k : Type) [Field k] (l : ℕ) (hl : 4 ≤ l) : InArtKL k l (AlgR4 k) := by
  have hnt : Nontrivial (AlgR4 k) := ⟨⟨0, 1, fun h => zero_ne_one (congr_arg AlgR4.a h)⟩⟩
  have hloc : IsLocalRing (AlgR4 k) := by
    refine IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun u => ?_
    by_cases ha : u.a = 0
    · right
      apply isUnit_of_a_ne_zero
      simp [ha]
    · exact Or.inl (isUnit_of_a_ne_zero ha)
  have hfinM : Module.Finite k (AlgR4 k) := Module.Finite.equiv (linEquiv k).symm
  have hfin : Module.finrank k (AlgR4 k) = 4 := by
    rw [LinearEquiv.finrank_eq (linEquiv k), Module.finrank_fin_fun]
  have hlen : Module.length (AlgR4 k) (AlgR4 k) ≤ (l : ℕ∞) :=
    length_le_of_finrank (F := k) l (hfin ▸ hl)
  have hart : IsArtinianRing (AlgR4 k) :=
    isArtinianRing_of_ltSeries_le l ((length_le_iff_ltSeries l).mp hlen)
  exact ⟨hloc, hart, hlen⟩

end AlgR4

lemma not_enforceable_of_four_le {k : Type} [Field k] [Countable k] {l : ℕ} (hl : 4 ≤ l)
    {M : Type} [CommRing M] [Algebra k M] : ¬ IsEnforceableModel k l M := by
  intro hM
  have hArt : InArtKL k l M := enforceable_inArtKL (by omega) hM
  -- Condition A: w₀^(l-1) ≠ 0 and w₀^l = 0
  let pA : Set (RingLit k) :=
    {.ne (termPow (.witness 0) (l - 1)) .zero, .eq (termPow (.witness 0) l) .zero}
  have hpA : IsCondition k l pA := by
    refine ⟨(Set.finite_singleton _).union (Set.finite_singleton _),
      TruncPoly k l, inferInstance, inferInstance,
      fun _ => Ideal.Quotient.mk _ Polynomial.X,
      truncPoly_inArtKL k k l (by omega), ?_⟩
    intro φ hφ
    rcases hφ with rfl | rfl
    · simp only [RingLit.Holds, eval_termPow, RingTerm.eval]
      intro h0
      rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton,
        Polynomial.X_pow_dvd_iff] at h0
      have := h0 (l - 1) (by omega)
      simp [Polynomial.coeff_X_pow] at this
    · simp only [RingLit.Holds, eval_termPow, RingTerm.eval]
      rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.subset_span (Set.mem_singleton _)
  -- Condition B: w₀^2 = 0, w₁^2 = 0, w₀*w₁ ≠ 0
  let pB : Set (RingLit k) :=
    {.eq (termPow (.witness 0) 2) .zero,
     .eq (termPow (.witness 1) 2) .zero,
     .ne (.mul (.witness 0) (.witness 1)) .zero}
  have hpB : IsCondition k l pB := by
    refine ⟨Set.toFinite pB,
      AlgR4 k, inferInstance, inferInstance,
      fun i => if i = 0 then ⟨0, 1, 0, 0⟩ else if i = 1 then ⟨0, 0, 1, 0⟩ else 0,
      AlgR4.inArtKL k l hl, ?_⟩
    intro φ hφ
    rcases hφ with rfl | rfl | rfl
    · simp only [RingLit.Holds, eval_termPow, RingTerm.eval, ↓reduceIte, sq]
      exact AlgR4.ext (by simp) (by simp) (by simp) (by simp)
    · simp only [RingLit.Holds, eval_termPow, RingTerm.eval, one_ne_zero, ↓reduceIte, sq]
      exact AlgR4.ext (by simp) (by simp) (by simp) (by simp)
    · simp only [RingLit.Holds, RingTerm.eval, ↓reduceIte, one_ne_zero]
      intro h0
      have hd := congr_arg AlgR4.d h0
      simp at hd
  obtain ⟨αA, hαA⟩ := enforceable_satisfies_condition hM hpA
  obtain ⟨αB, hαB⟩ := enforceable_satisfies_condition hM hpB
  let z : M := αA 0
  have hz_ne : z ^ (l - 1) ≠ 0 := by
    have := hαA (.ne (termPow (.witness 0) (l - 1)) .zero) (Or.inl rfl)
    simpa [RingLit.Holds, eval_termPow, RingTerm.eval] using this
  have hz_eq : z ^ l = 0 := by
    have := hαA (.eq (termPow (.witness 0) l) .zero) (Or.inr rfl)
    simpa [RingLit.Holds, eval_termPow, RingTerm.eval] using this
  let x : M := αB 0
  let y : M := αB 1
  have hx2 : x ^ 2 = 0 := by
    have := hαB (.eq (termPow (.witness 0) 2) .zero) (Or.inl rfl)
    simpa [RingLit.Holds, eval_termPow, RingTerm.eval] using this
  have hy2 : y ^ 2 = 0 := by
    have := hαB (.eq (termPow (.witness 1) 2) .zero) (Or.inr (Or.inl rfl))
    simpa [RingLit.Holds, eval_termPow, RingTerm.eval] using this
  have hxy : x * y ≠ 0 := by
    have := hαB (.ne (.mul (.witness 0) (.witness 1)) .zero) (Or.inr (Or.inr rfl))
    simpa [RingLit.Holds, RingTerm.eval] using this
  have hchain_strict : ∀ i < l, Ideal.span {z ^ (i + 1)} < Ideal.span {z ^ i} := by
    intro i hi
    refine lt_of_le_of_ne ?_ fun heq => ?_
    · rw [Ideal.span_singleton_le_span_singleton]
      exact ⟨z, by rw [pow_succ]⟩
    · have hmem : z ^ i ∈ Ideal.span {z ^ (i + 1)} := by
        rw [heq]; exact Ideal.subset_span (Set.mem_singleton _)
      rw [Ideal.mem_span_singleton] at hmem
      obtain ⟨r, hr⟩ := hmem
      have hmul : z ^ (l - 1) = z ^ (l - 1 - i) * z ^ i := by
        rw [← pow_add, Nat.sub_add_cancel (by omega)]
      rw [hmul, hr] at hz_ne
      have h0 : z ^ (l - 1 - i) * (z ^ (i + 1) * r) = z ^ l * r := by
        rw [← mul_assoc, ← pow_add, show l - 1 - i + (i + 1) = l by omega]
      rw [h0, hz_eq, zero_mul] at hz_ne
      exact hz_ne rfl
  have hisUnit_of_not_mem_z : ∀ u : M, u ∉ Ideal.span {z} → IsUnit u := by
    intro u hu
    let I : Ideal M := Ideal.span {z} ⊔ Ideal.span {u}
    have hlt_z : Ideal.span {z} < I :=
      lt_of_le_of_ne le_sup_left fun heq =>
        hu (heq.symm ▸ (le_sup_right : Ideal.span {u} ≤ I) (Ideal.subset_span rfl))
    have hI_top : I = ⊤ := by
      by_contra hne_top
      have hlt_top : I < ⊤ := lt_top_iff_ne_top.mpr hne_top
      let s : LTSeries (Submodule M M) :=
        { length := l + 1
          toFun := fun idx =>
            if idx.val = l + 1 then ⊤
            else if idx.val = l then I
            else Ideal.span {z ^ (l - idx.val)}
          step := fun idx => by
            show (if idx.castSucc.val = l + 1 then ⊤
                  else if idx.castSucc.val = l then I
                  else Ideal.span {z ^ (l - idx.castSucc.val)}) <
                 (if idx.succ.val = l + 1 then ⊤
                  else if idx.succ.val = l then I
                  else Ideal.span {z ^ (l - idx.succ.val)})
            have hlt_idx : idx.val < l + 1 := idx.isLt
            by_cases h1 : idx.val = l
            · simp only [Fin.val_castSucc, Fin.val_succ, h1, ↓reduceIte,
                show l ≠ l + 1 by omega]
              exact hlt_top
            · by_cases h2 : idx.val + 1 = l
              · simp only [Fin.val_castSucc, Fin.val_succ, h2, ↓reduceIte,
                  show idx.val ≠ l + 1 by omega, show idx.val ≠ l by omega,
                  show l ≠ l + 1 by omega, show l - idx.val = 1 by omega, pow_one]
                exact hlt_z
              · simp only [Fin.val_castSucc, Fin.val_succ,
                  show idx.val ≠ l + 1 by omega, show idx.val ≠ l by omega,
                  show idx.val + 1 ≠ l + 1 by omega, show idx.val + 1 ≠ l by omega, ↓reduceIte]
                have he1 : l - idx.val = (l - (idx.val + 1)) + 1 := by omega
                rw [he1]
                exact hchain_strict (l - (idx.val + 1)) (by omega) }
      have := (length_le_iff_ltSeries l).mp hArt.2.2 s
      simp [s] at this
    have h1 : (1 : M) ∈ I := hI_top ▸ Submodule.mem_top
    rw [Submodule.mem_sup] at h1
    obtain ⟨a, ha, b, hb, hab⟩ := h1
    rw [Ideal.mem_span_singleton] at ha hb
    obtain ⟨r, rfl⟩ := ha
    obtain ⟨s, rfl⟩ := hb
    have hbu : IsUnit (1 - z * r) := by
      have hnil : (z * r) ^ l = 0 := by rw [mul_pow, hz_eq, zero_mul]
      refine isUnit_of_mul_eq_one_comm _ (∑ i ∈ Finset.range l, (z * r) ^ i) ?_
      have hg := mul_geom_sum (z * r) l
      rw [hnil, zero_sub] at hg
      have : (1 - z * r) * (∑ i ∈ Finset.range l, (z * r) ^ i) =
          -((z * r - 1) * (∑ i ∈ Finset.range l, (z * r) ^ i)) := by ring
      rw [this, hg, neg_neg]
    have heq : u * s = 1 - z * r := by linear_combination hab
    rw [← heq] at hbu
    exact isUnit_of_mul_isUnit_left hbu
  have hsq_pow : ∀ v : M, v ^ 2 = 0 → v ≠ 0 → ∃ r : ℕ, 2 * r ≥ l ∧ v ∈ Ideal.span {z ^ r} := by
    intro v hv2 hv0
    classical
    have hex : ∃ r ≤ l, v ∉ Ideal.span {z ^ r} := by
      refine ⟨l, le_rfl, ?_⟩
      rw [hz_eq, Ideal.span_singleton_eq_bot.mpr rfl, Submodule.mem_bot]
      exact hv0
    let m := Nat.find hex
    have hm_spec : m ≤ l ∧ v ∉ Ideal.span {z ^ m} := Nat.find_spec hex
    have hm_pos : 0 < m := by
      by_contra h0
      have hm0 : m = 0 := by omega
      apply hm_spec.2
      rw [hm0, pow_zero, Ideal.span_singleton_one]
      exact Submodule.mem_top
    let r := m - 1
    have hmem : v ∈ Ideal.span {z ^ r} := by
      by_contra hnmem
      have := Nat.find_min hex (show r < m by omega)
      exact this ⟨by omega, hnmem⟩
    rw [Ideal.mem_span_singleton] at hmem
    obtain ⟨u, hvu⟩ := hmem
    have hu_nmem : u ∉ Ideal.span {z} := by
      intro huz
      rw [Ideal.mem_span_singleton] at huz
      obtain ⟨w, rfl⟩ := huz
      apply hm_spec.2
      rw [Ideal.mem_span_singleton, hvu]
      exact ⟨w, by rw [show m = r + 1 by omega, pow_succ]; ring⟩
    have hu : IsUnit u := hisUnit_of_not_mem_z u hu_nmem
    have hz2r : z ^ (2 * r) = 0 := by
      have h0 : z ^ (2 * r) * u ^ 2 = 0 := by
        calc z ^ (2 * r) * u ^ 2 = (z ^ r * u) ^ 2 := by rw [mul_pow, ← pow_mul]; ring
          _ = v ^ 2 := by rw [← hvu]
          _ = 0 := hv2
      exact (hu.pow 2).mul_left_eq_zero.mp h0
    have h2r : 2 * r ≥ l := by
      by_contra hlt
      push Not at hlt
      apply hz_ne
      rw [show l - 1 = 2 * r + (l - 1 - 2 * r) by omega, pow_add, hz2r, zero_mul]
    exact ⟨r, h2r, Ideal.mem_span_singleton.mpr ⟨u, hvu⟩⟩
  have hx0 : x ≠ 0 := fun h => hxy (by rw [h, zero_mul])
  have hy0 : y ≠ 0 := fun h => hxy (by rw [h, mul_zero])
  obtain ⟨r, hr, hxr⟩ := hsq_pow x hx2 hx0
  obtain ⟨s, hs, hys⟩ := hsq_pow y hy2 hy0
  rw [Ideal.mem_span_singleton] at hxr hys
  obtain ⟨u, hxu⟩ := hxr
  obtain ⟨v, hyv⟩ := hys
  apply hxy
  rw [hxu, hyv]
  calc z ^ r * u * (z ^ s * v) = z ^ (r + s) * (u * v) := by rw [pow_add]; ring
    _ = z ^ l * z ^ (r + s - l) * (u * v) := by
        rw [← pow_add, Nat.add_sub_of_le (by omega)]
    _ = 0 := by rw [hz_eq, zero_mul, zero_mul]

/-! ### Impossibility for `l ∈ {2, 3}` and `¬ PerfectField k` -/

lemma exists_non_pth_power_of_not_perfect {k : Type} [Field k] (hnp : ¬ PerfectField k) :
    ∃ (p : ℕ), p.Prime ∧ CharP k p ∧ ∃ u : k, ∀ x : k, x ^ p ≠ u := by
  obtain ⟨p, hp⟩ := CharP.exists k
  rcases CharP.char_is_prime_or_zero k p with hprime | rfl
  · have hExp : ExpChar k p := ExpChar.prime hprime
    refine ⟨p, hprime, hp, ?_⟩
    by_contra hall
    push Not at hall
    have hsurj : Function.Surjective (frobenius k p) := by
      intro u
      obtain ⟨x, hx⟩ := hall u
      exact ⟨x, by simpa [frobenius_def] using hx⟩
    have hpr : PerfectRing k p := PerfectRing.ofSurjective k p hsurj
    exact hnp (PerfectRing.toPerfectField k p)
  · have hcz : CharZero k := CharP.charP_to_charZero k
    exact absurd PerfectField.ofCharZero hnp

lemma irreducible_X_pow_sub_C_of_not_pth_power {k : Type} [Field k] {p : ℕ}
    (hp : p.Prime) [CharP k p] {u : k} (hu : ∀ x : k, x ^ p ≠ u) :
    Irreducible ((X : Polynomial k) ^ p - C u) := by
  let P : Polynomial k := X ^ p - C u
  have hdegP : P.natDegree = p := by
    have h1 : ((X : Polynomial k) ^ p).natDegree = p := natDegree_X_pow p
    have h2 : (C u).natDegree = 0 := natDegree_C u
    rw [show P = X ^ p - C u from rfl, natDegree_sub_eq_left_of_natDegree_lt]
    · exact h1
    · rw [h1, h2]; exact hp.pos
  have hP_monic : P.Monic := monic_X_pow_sub_C u hp.ne_zero
  let K := AlgebraicClosure k
  have hCharK : CharP K p := (RingHom.charP_iff_charP (algebraMap k K) p).mp inferInstance
  have hFactP : Fact p.Prime := ⟨hp⟩
  obtain ⟨α, hα⟩ : ∃ α : K, α ^ p = algebraMap k K u := by
    have hroot := IsAlgClosed.exists_root ((X : Polynomial K) ^ p - C (algebraMap k K u)) (by
      rw [degree_X_pow_sub_C hp.pos]
      exact Nat.cast_ne_zero.mpr hp.ne_zero)
    obtain ⟨α, hα⟩ := hroot
    rw [IsRoot.def, eval_sub, eval_pow, eval_X, eval_C, sub_eq_zero] at hα
    exact ⟨α, hα⟩
  have hP_map : P.map (algebraMap k K) = (X - C α) ^ p := by
    rw [Polynomial.map_sub, Polynomial.map_pow, map_X, map_C, ← hα,
      sub_pow_char, map_pow]
  rw [irreducible_iff]
  refine ⟨fun hunit => ?_, fun f g hfg => ?_⟩
  · have := natDegree_eq_zero_of_isUnit hunit
    rw [hdegP] at this
    exact hp.ne_zero this
  · by_contra hboth
    push Not at hboth
    obtain ⟨hf_nu, hg_nu⟩ := hboth
    have hf0 : f ≠ 0 := fun h => hP_monic.ne_zero (by change X ^ p - C u = 0; rw [hfg, h, zero_mul])
    have hg0 : g ≠ 0 := fun h => hP_monic.ne_zero (by change X ^ p - C u = 0; rw [hfg, h, mul_zero])
    have hf_pos : 0 < f.natDegree :=
      Nat.pos_of_ne_zero fun h0 => hf_nu (isUnit_iff_degree_eq_zero.mpr
        (by rw [degree_eq_natDegree hf0, h0]; rfl))
    have hg_pos : 0 < g.natDegree :=
      Nat.pos_of_ne_zero fun h0 => hg_nu (isUnit_iff_degree_eq_zero.mpr
        (by rw [degree_eq_natDegree hg0, h0]; rfl))
    have hsum_deg : f.natDegree + g.natDegree = p := by
      rw [← natDegree_mul hf0 hg0, ← hfg, hdegP]
    have hf_lt : f.natDegree < p := by omega
    let d := f.natDegree
    have hfdvd : f.map (algebraMap k K) ∣ (X - C α) ^ p := by
      rw [← hP_map]
      have hfg' : P = f * g := hfg
      rw [hfg', Polynomial.map_mul]
      exact dvd_mul_right _ _
    have hprime_lin : Prime (X - C α : Polynomial K) := (irreducible_X_sub_C α).prime
    rw [dvd_prime_pow hprime_lin] at hfdvd
    obtain ⟨m, _, hassoc⟩ := hfdvd
    obtain ⟨v, hv⟩ := hassoc
    have hfm0 : f.map (algebraMap k K) ≠ 0 :=
      (Polynomial.map_ne_zero_iff (algebraMap k K).injective).mpr hf0
    have hdeg_eq : d = m := by
      have h1 : (f.map (algebraMap k K) * ↑v).natDegree = d := by
        rw [natDegree_mul hfm0 v.ne_zero,
          natDegree_map_eq_of_injective (algebraMap k K).injective,
          natDegree_eq_zero_of_isUnit v.isUnit, add_zero]
      have h2 : ((X - C α : Polynomial K) ^ m).natDegree = m := by
        rw [natDegree_pow, natDegree_X_sub_C, mul_one]
      rw [← h1, hv, h2]
    subst hdeg_eq
    have hv_const : ∃ c : K, c ≠ 0 ∧ (v : Polynomial K) = C c := by
      have hdegv : (v : Polynomial K).natDegree = 0 := natDegree_eq_zero_of_isUnit v.isUnit
      refine ⟨(v : Polynomial K).coeff 0, ?_, eq_C_of_natDegree_eq_zero hdegv⟩
      intro h0
      apply v.ne_zero
      rw [eq_C_of_natDegree_eq_zero hdegv, h0, map_zero]
    obtain ⟨c, hc0, hvc⟩ := hv_const
    have hlead : algebraMap k K f.leadingCoeff * c = 1 := by
      have h1 := congr_arg Polynomial.leadingCoeff hv
      rw [leadingCoeff_mul, leadingCoeff_map_of_injective (algebraMap k K).injective,
        hvc, leadingCoeff_C, ((monic_X_sub_C α).pow d).leadingCoeff] at h1
      exact h1
    have hconst : algebraMap k K (f.coeff 0) * c = (-α) ^ d := by
      have h1 := congr_arg (fun q => Polynomial.eval 0 q) hv
      rw [eval_mul, eval_map, eval₂_at_zero, hvc, eval_C,
        eval_pow, eval_sub, eval_X, eval_C, zero_sub] at h1
      exact h1
    have hαd : ∃ b : k, algebraMap k K b = α ^ d := by
      refine ⟨(-1 : k) ^ d * f.coeff 0 / f.leadingCoeff, ?_⟩
      have hlcK : algebraMap k K f.leadingCoeff ≠ 0 := by
        intro h0; rw [h0, zero_mul] at hlead; exact zero_ne_one hlead
      have hdiv : algebraMap k K (f.coeff 0) / algebraMap k K f.leadingCoeff = (-α) ^ d := by
        rw [div_eq_iff hlcK]
        apply mul_right_cancel₀ hc0
        linear_combination hconst - (-α) ^ d * hlead
      rw [map_div₀, map_mul, map_pow, map_neg, map_one, mul_div_assoc, hdiv,
        neg_pow α d, ← mul_assoc, ← mul_pow]
      have hneg1 : (-1 : K) * (-1 : K) = 1 := by ring
      rw [hneg1, one_pow, one_mul]
    obtain ⟨b, hb⟩ := hαd
    have hcop : Nat.Coprime d p :=
      (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hf_pos hf_lt)).symm
    have hbez : (1 : ℤ) = (d : ℤ) * Nat.gcdA d p + (p : ℤ) * Nat.gcdB d p := by
      have := Nat.gcd_eq_gcd_ab d p
      rw [hcop.gcd_eq_one, Nat.cast_one] at this
      exact this
    have hα_ne : α ≠ 0 := by
      intro h0
      rw [h0, zero_pow hp.ne_zero] at hα
      have hu0 : u = 0 := (algebraMap k K).injective (by simpa using hα.symm)
      exact hu 0 (by rw [zero_pow hp.ne_zero, hu0])
    let x : k := b ^ Nat.gcdA d p * u ^ Nat.gcdB d p
    have hx_map : algebraMap k K x = α := by
      simp only [x, map_mul, map_zpow₀, hb, ← hα, ← zpow_natCast, ← zpow_mul, ← zpow_add₀ hα_ne]
      rw [← hbez, zpow_one]
    have hxp : x ^ p = u := by
      apply (algebraMap k K).injective
      rw [map_pow, hx_map, hα]
    exact hu x hxp

lemma quot_irred_pow_inArtKL {k : Type} [Field k] {P : Polynomial k}
    (hP : Irreducible P) (l : ℕ) (hl : 1 ≤ l) :
    InArtKL k l (Polynomial k ⧸ Ideal.span {P ^ l}) := by
  let R := Polynomial k ⧸ Ideal.span {P ^ l}
  have hP0 : P ≠ 0 := hP.ne_zero
  have hPl_nu : ¬ IsUnit (P ^ l) := fun hu =>
    hP.not_isUnit ((isUnit_pow_iff (by omega : l ≠ 0)).mp hu)
  have hnt : Nontrivial R := by
    refine ⟨⟨0, 1, fun h => ?_⟩⟩
    rw [← map_zero (Ideal.Quotient.mk _), ← map_one (Ideal.Quotient.mk _),
      Ideal.Quotient.eq, zero_sub, neg_mem_iff, Ideal.mem_span_singleton] at h
    exact hPl_nu (isUnit_of_dvd_one h)
  have hloc : IsLocalRing R := by
    refine IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun a => ?_
    obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective a
    by_cases hdvd : P ∣ g
    · right
      have hnil : (Ideal.Quotient.mk (Ideal.span {P ^ l}) g : R) ^ l = 0 := by
        rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
        exact pow_dvd_pow_of_dvd hdvd l
      let m : R := Ideal.Quotient.mk _ g
      refine isUnit_of_mul_eq_one_comm (1 - m) (∑ i ∈ Finset.range l, m ^ i) ?_
      have hg := mul_geom_sum m l
      rw [hnil, zero_sub] at hg
      have : (1 - m) * (∑ i ∈ Finset.range l, m ^ i) =
          -((m - 1) * (∑ i ∈ Finset.range l, m ^ i)) := by ring
      rw [this, hg, neg_neg]
    · left
      have hcop : IsCoprime P g := hP.coprime_iff_not_dvd.mpr hdvd
      have hcopL : IsCoprime (P ^ l) g := hcop.pow_left
      obtain ⟨s, t, hst⟩ := hcopL
      refine isUnit_of_mul_eq_one_comm _ (Ideal.Quotient.mk _ t) ?_
      rw [← map_mul, ← map_one (Ideal.Quotient.mk _), Ideal.Quotient.eq,
        Ideal.mem_span_singleton]
      exact ⟨-s, by linear_combination hst⟩
  have hlen : Module.length R R ≤ (l : ℕ∞) := by
    rw [length_le_iff_ltSeries]
    intro s
    have hex_r : ∀ I : Ideal R, ∃ r ≤ l,
        I.comap (Ideal.Quotient.mk (Ideal.span {P ^ l})) = Ideal.span {P ^ r} := by
      intro I
      let J := I.comap (Ideal.Quotient.mk (Ideal.span {P ^ l}))
      have hle : Ideal.span {P ^ l} ≤ J := by
        intro x hx
        change Ideal.Quotient.mk _ x ∈ I
        rw [Ideal.Quotient.eq_zero_iff_mem.mpr hx]
        exact I.zero_mem
      obtain ⟨q, hq⟩ := IsPrincipalIdealRing.principal J
      have hqdvd : q ∣ P ^ l := by
        have : P ^ l ∈ J := hle (Ideal.subset_span (Set.mem_singleton _))
        rw [hq, Ideal.mem_span_singleton] at this
        exact this
      rw [dvd_prime_pow hP.prime] at hqdvd
      obtain ⟨r, hr, hassoc⟩ := hqdvd
      refine ⟨r, hr, ?_⟩
      change J = Ideal.span {P ^ r}
      rw [hq]
      exact Ideal.span_singleton_eq_span_singleton.mpr hassoc
    choose r hr_le hr_eq using fun i : Fin (s.length + 1) => hex_r (s i)
    have hanti : StrictAnti r := by
      intro i j hij
      have hlt : s i < s j := s.strictMono hij
      have hle_comap : Ideal.span {P ^ r i} ≤ Ideal.span {P ^ r j} := by
        rw [← hr_eq i, ← hr_eq j]
        exact Ideal.comap_mono hlt.le
      have hne_comap : Ideal.span {P ^ r i} ≠ Ideal.span {P ^ r j} := by
        intro heq
        apply hlt.ne
        have h1 : Ideal.comap (Ideal.Quotient.mk (Ideal.span {P ^ l})) (s i) =
            Ideal.comap (Ideal.Quotient.mk (Ideal.span {P ^ l})) (s j) := by
          rw [hr_eq i, hr_eq j, heq]
        ext x
        obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
        exact SetLike.ext_iff.mp h1 y
      rw [Ideal.span_singleton_le_span_singleton] at hle_comap
      have hle_nat : r j ≤ r i := by
        by_contra hgt
        push Not at hgt
        have hdvd1 : P ^ (r j) ∣ P ^ (r i) := hle_comap
        have hdvd2 : P ^ (r i) * P ∣ P ^ (r i) :=
          dvd_trans (by rw [← pow_succ]; exact pow_dvd_pow P (by omega)) hdvd1
        obtain ⟨c, hc⟩ := hdvd2
        have h1 : P ^ (r i) * (P * c) = P ^ (r i) * 1 := by linear_combination hc.symm
        have h2 : P * c = 1 := mul_left_cancel₀ (pow_ne_zero _ hP0) h1
        exact hP.not_isUnit (isUnit_of_mul_eq_one_comm P c h2)
      refine lt_of_le_of_ne hle_nat fun heq => hne_comap (by rw [heq])
    have hcard : s.length + 1 ≤ l + 1 := by
      have hinj : Function.Injective (fun i : Fin (s.length + 1) =>
          (⟨r i, Nat.lt_succ_of_le (hr_le i)⟩ : Fin (l + 1))) := by
        intro i j hij
        have : r i = r j := congr_arg Fin.val hij
        exact hanti.injective this
      simpa using Fintype.card_le_of_injective _ hinj
    omega
  have hart : IsArtinianRing R :=
    isArtinianRing_of_ltSeries_le l ((length_le_iff_ltSeries l).mp hlen)
  exact ⟨hloc, hart, hlen⟩

lemma not_enforceable_of_not_perfect {k : Type} [Field k] [Countable k]
    (hnp : ¬ PerfectField k) {l : ℕ} (hl2 : l = 2 ∨ l = 3)
    {M : Type} [CommRing M] [Algebra k M] : ¬ IsEnforceableModel k l M := by
  intro hM
  have hl1 : 1 ≤ l := by omega
  have hArt : InArtKL k l M := enforceable_inArtKL hl1 hM
  obtain ⟨p, hp, hCharK, u, hu⟩ := exists_non_pth_power_of_not_perfect hnp
  have hIrred : Irreducible ((X : Polynomial k) ^ p - C u) :=
    irreducible_X_pow_sub_C_of_not_pth_power hp hu
  let pA : Set (RingLit k) := {.eq (termPow (.witness 0) p) (.const u)}
  have hpA : IsCondition k l pA := by
    have h1 := quot_irred_pow_inArtKL hIrred 1 le_rfl
    have hArtE : InArtKL k l (Polynomial k ⧸ Ideal.span {((X : Polynomial k) ^ p - C u) ^ 1}) :=
      ⟨h1.1, h1.2.1, le_trans h1.2.2 (by exact_mod_cast hl1)⟩
    refine ⟨Set.finite_singleton _, _, inferInstance, inferInstance,
      fun _ => Ideal.Quotient.mk _ X, hArtE, ?_⟩
    intro φ hφ
    rw [Set.mem_singleton_iff] at hφ; subst hφ
    simp only [RingLit.Holds, eval_termPow, RingTerm.eval]
    change (Ideal.Quotient.mk _ X) ^ p = Ideal.Quotient.mk _ (C u)
    rw [← map_pow, Ideal.Quotient.eq, pow_one]
    exact Ideal.subset_span (Set.mem_singleton _)
  let diffTerm : RingTerm k := termSub (termPow (.witness 0) p) (.const u)
  let pB : Set (RingLit k) :=
    {.ne (termPow diffTerm (l - 1)) .zero, .eq (termPow diffTerm l) .zero}
  have hpB : IsCondition k l pB := by
    refine ⟨(Set.finite_singleton _).union (Set.finite_singleton _),
      Polynomial k ⧸ Ideal.span {((X : Polynomial k) ^ p - C u) ^ l},
      inferInstance, inferInstance, fun _ => Ideal.Quotient.mk _ X,
      quot_irred_pow_inArtKL hIrred l hl1, ?_⟩
    intro φ hφ
    rcases hφ with rfl | rfl
    · simp only [RingLit.Holds, eval_termPow, eval_termSub, RingTerm.eval, diffTerm]
      change (Ideal.Quotient.mk _ X ^ p - Ideal.Quotient.mk _ (C u)) ^ (l - 1) ≠ 0
      rw [← map_pow, ← map_sub, ← map_pow]
      intro hdvd
      rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hdvd
      obtain ⟨c, hc⟩ := hdvd
      have hP0 : (X : Polynomial k) ^ p - C u ≠ 0 := hIrred.ne_zero
      have h1 : ((X : Polynomial k) ^ p - C u) ^ (l - 1) *
          (((X : Polynomial k) ^ p - C u) * c) =
          ((X : Polynomial k) ^ p - C u) ^ (l - 1) * 1 := by
        rw [← mul_assoc, ← pow_succ, Nat.sub_add_cancel hl1, mul_one]
        exact hc.symm
      have h2 := mul_left_cancel₀ (pow_ne_zero _ hP0) h1
      exact hIrred.not_isUnit (isUnit_of_mul_eq_one_comm _ _ h2)
    · simp only [RingLit.Holds, eval_termPow, eval_termSub, RingTerm.eval, diffTerm]
      change (Ideal.Quotient.mk _ X ^ p - Ideal.Quotient.mk _ (C u)) ^ l = 0
      rw [← map_pow, ← map_sub, ← map_pow, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.subset_span (Set.mem_singleton _)
  obtain ⟨αA, hαA⟩ := enforceable_satisfies_condition hM hpA
  obtain ⟨αB, hαB⟩ := enforceable_satisfies_condition hM hpB
  let y : M := αA 0
  let w : M := αB 0
  have hyp : y ^ p = algebraMap k M u := by
    have := hαA _ (Set.mem_singleton _)
    simpa [RingLit.Holds, eval_termPow, RingTerm.eval] using this
  have hw_ne : (w ^ p - algebraMap k M u) ^ (l - 1) ≠ 0 := by
    have := hαB _ (Or.inl rfl)
    simpa [RingLit.Holds, eval_termPow, eval_termSub, RingTerm.eval, diffTerm] using this
  have hw_eq : (w ^ p - algebraMap k M u) ^ l = 0 := by
    have := hαB _ (Or.inr rfl)
    simpa [RingLit.Holds, eval_termPow, eval_termSub, RingTerm.eval, diffTerm] using this
  have hloc := hArt.1
  have hCharM : CharP M p := (RingHom.charP_iff_charP (algebraMap k M) p).mp hCharK
  have hFactP : Fact p.Prime := ⟨hp⟩
  have hsubp : (w - y) ^ p = w ^ p - algebraMap k M u := by
    rw [sub_pow_char, hyp]
  have hmem_m : w - y ∈ IsLocalRing.maximalIdeal M := by
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    intro hu_wy
    have hpow0 : (w - y) ^ (p * l) = 0 := by rw [pow_mul, hsubp, hw_eq]
    exact (hu_wy.pow (p * l)).ne_zero hpow0
  have hmpow : (IsLocalRing.maximalIdeal M) ^ l = ⊥ := maxIdeal_pow_eq_bot l hArt.2.2
  have hge : l ≤ p * (l - 1) := by
    have hp2 : 2 ≤ p := hp.two_le
    rcases hl2 with rfl | rfl <;> nlinarith
  have hzero : (w ^ p - algebraMap k M u) ^ (l - 1) = 0 := by
    rw [← hsubp, ← pow_mul]
    have hmem : (w - y) ^ (p * (l - 1)) ∈ (IsLocalRing.maximalIdeal M) ^ (p * (l - 1)) :=
      Ideal.pow_mem_pow hmem_m _
    have hle : (IsLocalRing.maximalIdeal M) ^ (p * (l - 1)) ≤
        (IsLocalRing.maximalIdeal M) ^ l := Ideal.pow_le_pow_right hge
    have hbot := hle hmem
    rw [hmpow, Submodule.mem_bot] at hbot
    exact hbot
  exact hw_ne hzero

/-! ### Section 4a: Coefficient Field Theorem (`exists_coeff_field`) -/

lemma pow_add_taylor {R : Type*} [CommRing R] (a h : R) :
    ∀ n : ℕ, ∃ q : R, (a + h) ^ n = a ^ n + (n : R) * a ^ (n - 1) * h + h ^ 2 * q
  | 0 => ⟨0, by simp⟩
  | 1 => ⟨0, by simp⟩
  | n + 2 => by
      obtain ⟨q, hq⟩ := pow_add_taylor a h (n + 1)
      refine ⟨((n + 1 : ℕ) : R) * a ^ n + (a + h) * q, ?_⟩
      calc (a + h) ^ (n + 2)
          = (a + h) * (a + h) ^ (n + 1) := by rw [pow_succ']
        _ = (a + h) * (a ^ (n + 1) + ((n + 1 : ℕ) : R) * a ^ n * h + h ^ 2 * q) := by
            simpa using congr_arg ((a + h) * ·) hq
        _ = a ^ (n + 2) + ((n + 2 : ℕ) : R) * a ^ (n + 1) * h +
            h ^ 2 * (((n + 1 : ℕ) : R) * a ^ n + (a + h) * q) := by
            push_cast
            rw [pow_succ (a := a) (n := n + 1), pow_succ (a := a) (n := n)]
            ring

lemma poly_taylor {R : Type*} [CommRing R] (P : Polynomial R) (a h : R) :
    ∃ q : R, P.eval (a + h) = P.eval a + P.derivative.eval a * h + h ^ 2 * q := by
  induction P using Polynomial.induction_on' with
  | add p₁ p₂ ih₁ ih₂ =>
    obtain ⟨q₁, hq₁⟩ := ih₁
    obtain ⟨q₂, hq₂⟩ := ih₂
    refine ⟨q₁ + q₂, ?_⟩
    simp only [eval_add, derivative_add]
    linear_combination hq₁ + hq₂
  | monomial n c =>
    obtain ⟨q, hq⟩ := pow_add_taylor a h n
    refine ⟨c * q, ?_⟩
    simp only [eval_monomial, derivative_monomial]
    calc c * (a + h) ^ n
        = c * (a ^ n + (n : R) * a ^ (n - 1) * h + h ^ 2 * q) := by rw [hq]
      _ = c * a ^ n + c * (n : R) * a ^ (n - 1) * h + h ^ 2 * (c * q) := by ring

lemma subalgebra_exists_field {k R : Type} [Field k] [CommRing R] [Algebra k R]
    [Nontrivial R] (F : Subalgebra k R)
    (hF : ∀ x ∈ F, x ≠ 0 → ∃ y ∈ F, x * y = 1) :
    ∃ (K : Type) (_ : Field K) (_ : Algebra k K) (ι : K →ₐ[k] R),
      Function.Injective ι ∧ Set.range ι = (F : Set R) := by
  classical
  let hIsF : IsField F :=
    { exists_pair_ne := ⟨0, 1, zero_ne_one⟩
      mul_comm := mul_comm
      mul_inv_cancel := fun {x} hx => by
        obtain ⟨y, hy, hxy⟩ := hF x.1 x.2 (Subtype.coe_ne_coe.mpr hx)
        exact ⟨⟨y, hy⟩, Subtype.ext hxy⟩ }
  let hField : Field F := hIsF.toField
  let algMap : @RingHom k F _ hField.toNonAssocSemiring :=
    { toFun := fun a => ⟨algebraMap k R a, F.algebraMap_mem a⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun a b => Subtype.ext (map_mul _ a b)
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun a b => Subtype.ext (map_add _ a b) }
  let hAlg : @Algebra k F _ hField.toSemiring :=
    @RingHom.toAlgebra k F _ hField.toCommSemiring algMap
  let ι : @AlgHom k F R _ hField.toSemiring _ hAlg _ :=
    { toFun := Subtype.val
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl
      commutes' := fun _ => rfl }
  refine ⟨F, hField, hAlg, ι, Subtype.val_injective, ?_⟩
  ext x
  exact ⟨fun ⟨y, hy⟩ => hy ▸ y.2, fun hx => ⟨⟨x, hx⟩, rfl⟩⟩

lemma exists_coeff_field_charZero {k R : Type} [Field k] [CharZero k]
    [CommRing R] [Algebra k R] [IsLocalRing R] {l : ℕ} (hl3 : l ≤ 3)
    (hmpow : (IsLocalRing.maximalIdeal R) ^ l = ⊥) :
    ∃ (F : Subalgebra k R),
      (∀ x ∈ F, x ≠ 0 → ∃ y ∈ F, x * y = 1) ∧
      ∀ r : R, ∃ x ∈ F, r - x ∈ IsLocalRing.maximalIdeal R := by
  let m := IsLocalRing.maximalIdeal R
  let S : Set (Set R) :=
    {s | ∃ F : Subalgebra k R, (F : Set R) = s ∧ ∀ x ∈ F, x ≠ 0 → ∃ y ∈ F, x * y = 1}
  have hbot_mem : ((⊥ : Subalgebra k R) : Set R) ∈ S := by
    refine ⟨⊥, rfl, fun x hx hx0 => ?_⟩
    rw [Algebra.mem_bot] at hx
    obtain ⟨a, rfl⟩ := hx
    have ha0 : a ≠ 0 := fun h => hx0 (by simp [h])
    exact ⟨algebraMap k R a⁻¹, Algebra.mem_bot.mpr ⟨a⁻¹, rfl⟩, by
      rw [← map_mul, mul_inv_cancel₀ ha0, map_one]⟩
  have hzorn : ∀ c ⊆ S, IsChain (· ⊆ ·) c → c.Nonempty → ∃ ub ∈ S, ∀ s ∈ c, s ⊆ ub := by
    intro c hcS hchain ⟨s₀, hs₀⟩
    have hmem_F : ∀ s ∈ c, ∃ F : Subalgebra k R, (F : Set R) = s ∧
        ∀ x ∈ F, x ≠ 0 → ∃ y ∈ F, x * y = 1 := fun s hs => hcS hs
    let U : Subalgebra k R :=
      { carrier := ⋃₀ c
        mul_mem' := fun {x y} hx hy => by
          obtain ⟨sx, hsx, hxs⟩ := hx
          obtain ⟨sy, hsy, hys⟩ := hy
          rcases hchain.total hsx hsy with hsub | hsub
          · obtain ⟨F, rfl, _⟩ := hmem_F sy hsy
            exact ⟨(F : Set R), hsy, F.mul_mem (hsub hxs) hys⟩
          · obtain ⟨F, rfl, _⟩ := hmem_F sx hsx
            exact ⟨(F : Set R), hsx, F.mul_mem hxs (hsub hys)⟩
        add_mem' := fun {x y} hx hy => by
          obtain ⟨sx, hsx, hxs⟩ := hx
          obtain ⟨sy, hsy, hys⟩ := hy
          rcases hchain.total hsx hsy with hsub | hsub
          · obtain ⟨F, rfl, _⟩ := hmem_F sy hsy
            exact ⟨(F : Set R), hsy, F.add_mem (hsub hxs) hys⟩
          · obtain ⟨F, rfl, _⟩ := hmem_F sx hsx
            exact ⟨(F : Set R), hsx, F.add_mem hxs (hsub hys)⟩
        algebraMap_mem' := fun a => by
          obtain ⟨F, rfl, _⟩ := hmem_F s₀ hs₀
          exact ⟨(F : Set R), hs₀, F.algebraMap_mem a⟩ }
    refine ⟨(U : Set R), ⟨U, rfl, fun x hx hx0 => ?_⟩, fun s hs => Set.subset_sUnion_of_mem hs⟩
    obtain ⟨sx, hsx, hxs⟩ := hx
    obtain ⟨F, rfl, hF⟩ := hmem_F sx hsx
    obtain ⟨y, hy, hxy⟩ := hF x hxs hx0
    exact ⟨y, ⟨(F : Set R), hsx, hy⟩, hxy⟩
  obtain ⟨sMax, _, hMax⟩ := zorn_subset_nonempty S hzorn _ hbot_mem
  obtain ⟨F, rfl, hF⟩ := hMax.prop
  refine ⟨F, hF, ?_⟩
  by_contra hnsurj
  push Not at hnsurj
  obtain ⟨r, hr⟩ := hnsurj
  obtain ⟨K, hFK, hAlgK, ι, hι_inj, hι_range⟩ := subalgebra_exists_field F hF
  have hK_inter_m : ∀ x : K, ι x ∈ m → x = 0 := by
    intro x hxm
    by_contra hx0
    have hu : IsUnit (ι x) := (IsUnit.mk0 x hx0).map ι.toRingHom
    exact (IsLocalRing.mem_maximalIdeal (ι x)).mp hxm hu
  have hCharK : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  have hPerfK : PerfectField K := PerfectField.ofCharZero
  by_cases halg : ∃ P : Polynomial K, P ≠ 0 ∧ (P.map ι.toRingHom).eval r ∈ m
  · classical
    have hex_deg : ∃ d : ℕ, ∃ P : Polynomial K,
        P ≠ 0 ∧ P.natDegree = d ∧ (P.map ι.toRingHom).eval r ∈ m := by
      obtain ⟨P, hP0, hPm⟩ := halg
      exact ⟨P.natDegree, P, hP0, rfl, hPm⟩
    let d := Nat.find hex_deg
    obtain ⟨P, hP0, hPdeg, hPm⟩ := Nat.find_spec hex_deg
    have hPdeg' : P.natDegree = d := hPdeg
    have hPmin : ∀ Q : Polynomial K, Q ≠ 0 → Q.natDegree < d →
        (Q.map ι.toRingHom).eval r ∉ m := by
      intro Q hQ0 hQlt hQm
      exact Nat.find_min hex_deg hQlt ⟨Q, hQ0, rfl, hQm⟩
    have hd_pos : 0 < d := by
      by_contra hd0
      have hd0' : d = 0 := by omega
      have hP_C : P = C (P.coeff 0) := eq_C_of_natDegree_eq_zero (hPdeg'.trans hd0')
      have hc0 : P.coeff 0 ≠ 0 := fun h => hP0 (by rw [hP_C, h, map_zero])
      rw [hP_C, map_C, eval_C] at hPm
      exact hc0 (hK_inter_m (P.coeff 0) hPm)
    have hPirr : Irreducible P := by
      rw [irreducible_iff]
      refine ⟨fun hu => ?_, fun A B hAB => ?_⟩
      · have := natDegree_eq_zero_of_isUnit hu; omega
      · by_contra hboth
        push Not at hboth
        have hA0 : A ≠ 0 := fun h => hP0 (by rw [hAB, h, zero_mul])
        have hB0 : B ≠ 0 := fun h => hP0 (by rw [hAB, h, mul_zero])
        have hA_pos : 0 < A.natDegree := Nat.pos_of_ne_zero fun h0 =>
          hboth.1 (isUnit_iff_degree_eq_zero.mpr (by rw [degree_eq_natDegree hA0, h0]; rfl))
        have hB_pos : 0 < B.natDegree := Nat.pos_of_ne_zero fun h0 =>
          hboth.2 (isUnit_iff_degree_eq_zero.mpr (by rw [degree_eq_natDegree hB0, h0]; rfl))
        have hsum : A.natDegree + B.natDegree = d := by
          rw [← natDegree_mul hA0 hB0, ← hAB, hPdeg']
        rw [hAB, Polynomial.map_mul, eval_mul] at hPm
        have hmPrime : m.IsPrime := (IsLocalRing.maximalIdeal.isMaximal R).isPrime
        rcases hmPrime.mem_or_mem hPm with hAm | hBm
        · exact hPmin A hA0 (by omega) hAm
        · exact hPmin B hB0 (by omega) hBm
    have hPsep : P.Separable := PerfectField.separable_of_irreducible hPirr
    have hPderiv0 : P.derivative ≠ 0 :=
      (Polynomial.separable_iff_derivative_ne_zero hPirr).mp hPsep
    have hPderiv_lt : P.derivative.natDegree < d := by
      rw [← hPdeg']; exact natDegree_derivative_lt (by omega)
    have hPderiv_nm : (P.derivative.map ι.toRingHom).eval r ∉ m :=
      hPmin P.derivative hPderiv0 hPderiv_lt
    let PR : Polynomial R := P.map ι.toRingHom
    have hPR_deriv : PR.derivative = P.derivative.map ι.toRingHom :=
      Polynomial.derivative_map P ι.toRingHom
    have hderiv_unit : IsUnit (PR.derivative.eval r) := by
      rw [hPR_deriv]
      by_contra hnu
      exact hPderiv_nm ((IsLocalRing.mem_maximalIdeal _).mpr hnu)
    obtain ⟨u₀, hu₀⟩ := hderiv_unit
    let h₀ : R := -(PR.eval r) * ↑u₀⁻¹
    have hh₀m : h₀ ∈ m := Ideal.mul_mem_right _ m (m.neg_mem hPm)
    let r₁ : R := r + h₀
    have hr₁_eval : PR.eval r₁ ∈ m ^ 2 := by
      obtain ⟨q₀, hq₀⟩ := poly_taylor PR r h₀
      have hcancel : PR.eval r + PR.derivative.eval r * h₀ = 0 := by
        simp only [h₀, ← hu₀]
        calc PR.eval r + ↑u₀ * (-(PR.eval r) * ↑u₀⁻¹)
            = PR.eval r - PR.eval r * (↑u₀ * ↑u₀⁻¹) := by ring
          _ = PR.eval r - PR.eval r * 1 := by rw [Units.mul_inv]
          _ = 0 := by ring
      rw [show r₁ = r + h₀ from rfl, hq₀, hcancel, zero_add]
      exact Ideal.mul_mem_right q₀ (m ^ 2) (Ideal.pow_mem_pow hh₀m 2)
    have hderiv1_unit : IsUnit (PR.derivative.eval r₁) := by
      obtain ⟨qd, hqd⟩ := poly_taylor PR.derivative r h₀
      have hdiff : PR.derivative.eval r₁ - PR.derivative.eval r ∈ m := by
        rw [show r₁ = r + h₀ from rfl, hqd]
        have : PR.derivative.eval r + PR.derivative.derivative.eval r * h₀ + h₀ ^ 2 * qd -
            PR.derivative.eval r = h₀ * (PR.derivative.derivative.eval r + h₀ * qd) := by ring
        rw [this]
        exact Ideal.mul_mem_right _ m hh₀m
      by_contra hnu
      have h1m : PR.derivative.eval r₁ ∈ m := (IsLocalRing.mem_maximalIdeal _).mpr hnu
      have h0m : PR.derivative.eval r ∈ m := by
        have := m.sub_mem h1m hdiff
        simpa using this
      exact hPderiv_nm (hPR_deriv ▸ h0m)
    obtain ⟨u₁, hu₁⟩ := hderiv1_unit
    let h₁ : R := -(PR.eval r₁) * ↑u₁⁻¹
    have hh₁m2 : h₁ ∈ m ^ 2 := Ideal.mul_mem_right _ (m ^ 2) ((m ^ 2).neg_mem hr₁_eval)
    let r₂ : R := r₁ + h₁
    have hr₂_zero : PR.eval r₂ = 0 := by
      obtain ⟨q₁, hq₁⟩ := poly_taylor PR r₁ h₁
      have hcancel : PR.eval r₁ + PR.derivative.eval r₁ * h₁ = 0 := by
        simp only [h₁, ← hu₁]
        calc PR.eval r₁ + ↑u₁ * (-(PR.eval r₁) * ↑u₁⁻¹)
            = PR.eval r₁ - PR.eval r₁ * (↑u₁ * ↑u₁⁻¹) := by ring
          _ = PR.eval r₁ - PR.eval r₁ * 1 := by rw [Units.mul_inv]
          _ = 0 := by ring
      have hmem4 : PR.eval r₂ ∈ m ^ 4 := by
        rw [show r₂ = r₁ + h₁ from rfl, hq₁, hcancel, zero_add]
        have hsq4 : h₁ ^ 2 ∈ m ^ 4 := by
          rw [sq, show (4 : ℕ) = 2 + 2 from rfl, pow_add]
          exact Ideal.mul_mem_mul hh₁m2 hh₁m2
        exact Ideal.mul_mem_right q₁ (m ^ 4) hsq4
      have hle : m ^ 4 ≤ m ^ l := Ideal.pow_le_pow_right (by omega)
      have hbot := hle hmem4
      rw [hmpow, Submodule.mem_bot] at hbot
      exact hbot
    have hr₂_sub : r - r₂ ∈ m := by
      have h1m : h₁ ∈ m := Ideal.pow_le_self (by norm_num) hh₁m2
      have : r - r₂ = -(h₀ + h₁) := by simp only [r₂, r₁]; ring
      rw [this]
      exact m.neg_mem (m.add_mem hh₀m h1m)
    let F' : Subalgebra k R :=
      { carrier := {x : R | ∃ Q : Polynomial K, (Q.map ι.toRingHom).eval r₂ = x}
        mul_mem' := by
          rintro _ _ ⟨Q₁, rfl⟩ ⟨Q₂, rfl⟩
          exact ⟨Q₁ * Q₂, by simp [Polynomial.map_mul, eval_mul]⟩
        add_mem' := by
          rintro _ _ ⟨Q₁, rfl⟩ ⟨Q₂, rfl⟩
          exact ⟨Q₁ + Q₂, by simp [Polynomial.map_add, eval_add]⟩
        algebraMap_mem' := fun a =>
          ⟨C (algebraMap k K a), by simp [map_C, eval_C]⟩ }
    have hF_le : (F : Set R) ⊆ (F' : Set R) := fun x hx => by
      have hx' : x ∈ Set.range ι := hι_range.symm ▸ hx
      obtain ⟨a, rfl⟩ := hx'
      exact ⟨C a, by simp [map_C, eval_C]⟩
    have hF'_in : (F' : Set R) ∈ S := by
      refine ⟨F', rfl, ?_⟩
      rintro x ⟨Q, rfl⟩ hx0
      have hndvd : ¬ (P ∣ Q) := by
        rintro ⟨T, rfl⟩
        apply hx0
        simp only [Polynomial.map_mul, eval_mul, show P.map ι.toRingHom = PR from rfl,
          hr₂_zero, zero_mul]
      have hcop : IsCoprime P Q := hPirr.coprime_iff_not_dvd.mpr hndvd
      obtain ⟨A, B, hAB⟩ := hcop
      refine ⟨(B.map ι.toRingHom).eval r₂, ⟨B, rfl⟩, ?_⟩
      have h1 := congr_arg (fun G : Polynomial K => (G.map ι.toRingHom).eval r₂) hAB
      simp only [Polynomial.map_add, Polynomial.map_mul, eval_add, eval_mul,
        Polynomial.map_one, eval_one, show P.map ι.toRingHom = PR from rfl,
        hr₂_zero, mul_zero, zero_add] at h1
      rw [mul_comm]
      exact h1
    have hEq : (F' : Set R) ⊆ (F : Set R) := hMax.le_of_ge hF'_in hF_le
    have hr₂_in_F' : r₂ ∈ (F' : Set R) := ⟨X, by simp⟩
    exact hr r₂ (hEq hr₂_in_F') hr₂_sub
  · push Not at halg
    have hunit_eval : ∀ Q : Polynomial K, Q ≠ 0 → IsUnit ((Q.map ι.toRingHom).eval r) := by
      intro Q hQ0
      by_contra hnu
      exact halg Q hQ0 ((IsLocalRing.mem_maximalIdeal _).mpr hnu)
    let F' : Subalgebra k R :=
      { carrier := {x : R | ∃ P Q : Polynomial K, Q ≠ 0 ∧
          x * (Q.map ι.toRingHom).eval r = (P.map ι.toRingHom).eval r}
        mul_mem' := by
          rintro x y ⟨P₁, Q₁, hQ₁, h₁⟩ ⟨P₂, Q₂, hQ₂, h₂⟩
          refine ⟨P₁ * P₂, Q₁ * Q₂, mul_ne_zero hQ₁ hQ₂, ?_⟩
          simp only [Polynomial.map_mul, eval_mul]
          calc x * y * ((Q₁.map ι.toRingHom).eval r * (Q₂.map ι.toRingHom).eval r)
              = (x * (Q₁.map ι.toRingHom).eval r) * (y * (Q₂.map ι.toRingHom).eval r) := by ring
            _ = (P₁.map ι.toRingHom).eval r * (P₂.map ι.toRingHom).eval r := by rw [h₁, h₂]
        add_mem' := by
          rintro x y ⟨P₁, Q₁, hQ₁, h₁⟩ ⟨P₂, Q₂, hQ₂, h₂⟩
          refine ⟨P₁ * Q₂ + P₂ * Q₁, Q₁ * Q₂, mul_ne_zero hQ₁ hQ₂, ?_⟩
          simp only [Polynomial.map_add, Polynomial.map_mul, eval_add, eval_mul]
          calc (x + y) * ((Q₁.map ι.toRingHom).eval r * (Q₂.map ι.toRingHom).eval r)
              = (x * (Q₁.map ι.toRingHom).eval r) * (Q₂.map ι.toRingHom).eval r +
                (y * (Q₂.map ι.toRingHom).eval r) * (Q₁.map ι.toRingHom).eval r := by ring
            _ = (P₁.map ι.toRingHom).eval r * (Q₂.map ι.toRingHom).eval r +
                (P₂.map ι.toRingHom).eval r * (Q₁.map ι.toRingHom).eval r := by rw [h₁, h₂]
        algebraMap_mem' := fun a =>
          ⟨C (algebraMap k K a), 1, one_ne_zero, by simp [map_C, eval_C]⟩ }
    have hF_le : (F : Set R) ⊆ (F' : Set R) := fun x hx => by
      have hx' : x ∈ Set.range ι := hι_range.symm ▸ hx
      obtain ⟨a, rfl⟩ := hx'
      exact ⟨C a, 1, one_ne_zero, by simp [map_C, eval_C]⟩
    have hF'_in : (F' : Set R) ∈ S := by
      refine ⟨F', rfl, ?_⟩
      rintro x ⟨P, Q, hQ, hxQ⟩ hx0
      have hP0 : P ≠ 0 := by
        intro hP
        rw [hP, Polynomial.map_zero, eval_zero] at hxQ
        exact hx0 ((hunit_eval Q hQ).mul_left_eq_zero.mp hxQ)
      obtain ⟨uP, huP⟩ := hunit_eval P hP0
      let y : R := (Q.map ι.toRingHom).eval r * ↑uP⁻¹
      refine ⟨y, ⟨Q, P, hP0, ?_⟩, ?_⟩
      · simp only [y, ← huP, mul_assoc, Units.inv_mul, mul_one]
      · simp only [y, ← mul_assoc, hxQ, ← huP, Units.mul_inv]
    have hEq : (F' : Set R) ⊆ (F : Set R) := hMax.le_of_ge hF'_in hF_le
    have hr_in_F' : r ∈ (F' : Set R) := ⟨X, 1, one_ne_zero, by simp⟩
    exact hr r (hEq hr_in_F') (by rw [sub_self]; exact m.zero_mem)

/-- Monomial product `∏ b^{e b}` in a commutative ring for a finitely supported exponent map. -/
noncomputable def finsuppPowProd {R : Type*} [CommRing R] {ι : Type*} (f : ι → R) {q : ℕ}
    [NeZero q] (e : ι →₀ Fin q) : R :=
  e.prod (fun i a => (f i) ^ (a : ℕ))

lemma finsuppPowProd_zero {R : Type*} [CommRing R] {ι : Type*} (f : ι → R) {q : ℕ} [NeZero q] :
    finsuppPowProd f (0 : ι →₀ Fin q) = 1 := by
  simp [finsuppPowProd]

lemma finsuppPowProd_map {R S : Type*} [CommRing R] [CommRing S] (g : R →+* S)
    {ι : Type*} (f : ι → R) {q : ℕ} [NeZero q] (e : ι →₀ Fin q) :
    g (finsuppPowProd f e) = finsuppPowProd (g ∘ f) e := by
  unfold finsuppPowProd
  rw [Finsupp.prod, map_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp [Function.comp]

lemma finsuppPowProd_mul_reduce {R : Type*} [CommRing R] {ι : Type*} (f : ι → R)
    {q : ℕ} [NeZero q] (e₁ e₂ : ι →₀ Fin q) :
    ∃ (c : R) (e : ι →₀ Fin q),
      finsuppPowProd f e₁ * finsuppPowProd f e₂ = c ^ q * finsuppPowProd f e := by
  classical
  have hq : 0 < q := NeZero.pos q
  let s : Finset ι := e₁.support ∪ e₂.support
  have hprod : ∀ e : ι →₀ Fin q, e.support ⊆ s →
      finsuppPowProd f e = ∏ i ∈ s, (f i) ^ (e i : ℕ) := by
    intro e he
    unfold finsuppPowProd Finsupp.prod
    exact Finset.prod_subset he fun i _ hi => by
      have : e i = 0 := Finsupp.notMem_support_iff.mp hi
      simp [this]
  let quotFun : ι → ℕ := fun i => ((e₁ i : ℕ) + (e₂ i : ℕ)) / q
  let remFun : ι → Fin q := fun i => ⟨((e₁ i : ℕ) + (e₂ i : ℕ)) % q, Nat.mod_lt _ hq⟩
  let e : ι →₀ Fin q := Finsupp.onFinset s remFun fun i hi => by
    by_contra hns
    have h1 : e₁ i = 0 := Finsupp.notMem_support_iff.mp (fun h => hns (Finset.mem_union_left _ h))
    have h2 : e₂ i = 0 := Finsupp.notMem_support_iff.mp (fun h => hns (Finset.mem_union_right _ h))
    apply hi
    ext
    simp [remFun, h1, h2]
  have he_supp : e.support ⊆ s := Finsupp.support_onFinset_subset
  refine ⟨∏ i ∈ s, (f i) ^ (quotFun i), e, ?_⟩
  rw [hprod e₁ Finset.subset_union_left, hprod e₂ Finset.subset_union_right, hprod e he_supp,
    ← Finset.prod_mul_distrib, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← pow_add, ← pow_mul, ← pow_add]
  congr 1
  simp only [e, Finsupp.onFinset_apply, quotFun, remFun]
  have hdm := Nat.div_add_mod ((e₁ i : ℕ) + (e₂ i : ℕ)) q
  linarith

lemma finset_sum_pow_char {R : Type*} [CommRing R] {p : ℕ} (hp : p.Prime) [CharP R p]
    {ι : Type*} (s : Finset ι) (f : ι → R) :
    (∑ i ∈ s, f i) ^ p = ∑ i ∈ s, (f i) ^ p := by
  classical
  have hFactP : Fact p.Prime := ⟨hp⟩
  induction s using Finset.induction_on with
  | empty => simp [zero_pow hp.ne_zero]
  | @insert a t hat ih =>
    rw [Finset.sum_insert hat, Finset.sum_insert hat, add_pow_char, ih]

lemma exists_p_basis_charP {E : Type} [Field E] {p : ℕ} (hp : p.Prime) [CharP E p]
    [NeZero p] [NeZero (p ^ 2)] :
    ∃ B : Set E,
      (∀ x : E, ∃ (s : Finset (B →₀ Fin p)) (c : (B →₀ Fin p) → E),
        x = ∑ e ∈ s, (c e) ^ p * finsuppPowProd (Subtype.val : B → E) e) ∧
      (∀ (s : Finset (B →₀ Fin (p ^ 2))) (c : (B →₀ Fin (p ^ 2)) → E),
        (∑ e ∈ s, (c e) ^ (p ^ 2) * finsuppPowProd (Subtype.val : B → E) e) = 0 →
        ∀ e ∈ s, c e = 0) := by
  classical
  have hFactP : Fact p.Prime := ⟨hp⟩
  let IsPIndep (B : Set E) : Prop :=
    ∀ (s : Finset (B →₀ Fin p)) (c : (B →₀ Fin p) → E),
      (∑ e ∈ s, (c e) ^ p * finsuppPowProd (Subtype.val : B → E) e) = 0 →
      ∀ e ∈ s, c e = 0
  have hemp : IsPIndep ∅ := by
    intro s c hsum e he
    have he0 : e = 0 := by ext ⟨x, hx⟩; exact False.elim hx
    have hs : s = {0} := by
      ext f
      have hf0 : f = 0 := by ext ⟨x, hx⟩; exact False.elim hx
      subst hf0; simp [he0 ▸ he]
    rw [hs, Finset.sum_singleton, finsuppPowProd_zero, mul_one] at hsum
    subst he0
    exact eq_zero_of_pow_eq_zero hsum
  have hzorn : ∀ ch ⊆ {B : Set E | IsPIndep B}, IsChain (· ⊆ ·) ch → ch.Nonempty →
      ∃ ub ∈ {B : Set E | IsPIndep B}, ∀ B ∈ ch, B ⊆ ub := by
    intro ch hch hchain ⟨B₀, hB₀⟩
    refine ⟨⋃₀ ch, ?_, fun B hB => Set.subset_sUnion_of_mem hB⟩
    intro s c hsum e he
    let finU : Finset E := s.biUnion (fun f => f.support.image Subtype.val)
    have hfinU_sub : (finU : Set E) ⊆ ⋃₀ ch := by
      intro x hx
      simp only [finU, Finset.mem_coe, Finset.mem_biUnion, Finset.mem_image] at hx
      obtain ⟨_, _, b, _, rfl⟩ := hx
      exact b.2
    have hexB : ∀ t : Finset E, (t : Set E) ⊆ ⋃₀ ch → ∃ B ∈ ch, (t : Set E) ⊆ B := by
      intro t
      induction t using Finset.induction_on with
      | empty => intro _; exact ⟨B₀, hB₀, by simp⟩
      | @insert x t _ ih =>
        intro htU
        have hxU : x ∈ ⋃₀ ch := htU (by simp)
        obtain ⟨Bx, hBx, hxBx⟩ := hxU
        obtain ⟨Bt, hBt, htBt⟩ := ih (fun y hy => htU (by simp [hy]))
        rcases hchain.total hBx hBt with hle | hle
        · refine ⟨Bt, hBt, fun y hy => ?_⟩
          simp only [Finset.coe_insert, Set.mem_insert_iff] at hy
          rcases hy with rfl | hy
          · exact hle hxBx
          · exact htBt hy
        · refine ⟨Bx, hBx, fun y hy => ?_⟩
          simp only [Finset.coe_insert, Set.mem_insert_iff] at hy
          rcases hy with rfl | hy
          · exact hxBx
          · exact hle (htBt hy)
    obtain ⟨B, hBch, hfin_in_B⟩ := hexB finU hfinU_sub
    have hBindep : IsPIndep B := hch hBch
    let liftB : B → (⋃₀ ch : Set E) := fun b => ⟨b.1, Set.mem_sUnion_of_mem b.2 hBch⟩
    have hliftB_inj : Function.Injective liftB := fun a b h =>
      Subtype.ext (congr_arg (Subtype.val : (⋃₀ ch : Set E) → E) h)
    let restrict : (⋃₀ ch →₀ Fin p) → (B →₀ Fin p) := fun f =>
      Finsupp.onFinset (f.support.preimage liftB (hliftB_inj.injOn))
        (fun b => f (liftB b))
        (by intro b hb
            rw [Finset.mem_preimage, Finsupp.mem_support_iff]
            exact hb)
    have hrest_inj : ∀ f₁ ∈ s, ∀ f₂ ∈ s, restrict f₁ = restrict f₂ → f₁ = f₂ := by
      intro f₁ hf₁ f₂ hf₂ heq
      refine Finsupp.ext fun b => ?_
      by_cases hb : b.1 ∈ B
      · have := congr_arg (fun g : B →₀ Fin p => g ⟨b.1, hb⟩) heq
        simpa [restrict, liftB] using this
      · have h1 : b ∉ f₁.support := fun hm => hb (hfin_in_B (by
          simp only [finU, Finset.mem_coe, Finset.mem_biUnion, Finset.mem_image]
          exact ⟨f₁, hf₁, b, hm, rfl⟩))
        have h2 : b ∉ f₂.support := fun hm => hb (hfin_in_B (by
          simp only [finU, Finset.mem_coe, Finset.mem_biUnion, Finset.mem_image]
          exact ⟨f₂, hf₂, b, hm, rfl⟩))
        rw [Finsupp.notMem_support_iff.mp h1, Finsupp.notMem_support_iff.mp h2]
    have hprod_rest : ∀ f ∈ s,
        finsuppPowProd (Subtype.val : B → E) (restrict f) =
        finsuppPowProd (Subtype.val : ⋃₀ ch → E) f := by
      intro f hf
      unfold finsuppPowProd Finsupp.prod
      refine Finset.prod_nbij liftB ?_ ?_ ?_ ?_
      · intro b hb
        rw [Finsupp.mem_support_iff] at hb ⊢
        simpa [restrict] using hb
      · intro a _ b _ hab; exact hliftB_inj hab
      · intro b hb
        have hbB : b.1 ∈ B := hfin_in_B (by
          simp only [finU, Finset.mem_coe, Finset.mem_biUnion, Finset.mem_image]
          exact ⟨f, hf, b, hb, rfl⟩)
        refine ⟨⟨b.1, hbB⟩, ?_, rfl⟩
        rw [Finset.mem_coe, Finsupp.mem_support_iff]
        simpa [restrict, liftB] using Finsupp.mem_support_iff.mp hb
      · intro b _; simp [restrict, liftB]
    let cB : (B →₀ Fin p) → E := fun g =>
      if hg : ∃ f ∈ s, restrict f = g then c hg.choose else 0
    have hcB : ∀ f ∈ s, cB (restrict f) = c f := by
      intro f hf
      have hex : ∃ f' ∈ s, restrict f' = restrict f := ⟨f, hf, rfl⟩
      simp only [cB, dif_pos hex]
      exact congr_arg c (hrest_inj _ hex.choose_spec.1 f hf hex.choose_spec.2)
    have hsumB : ∑ g ∈ s.image restrict,
        (cB g) ^ p * finsuppPowProd (Subtype.val : B → E) g = 0 := by
      rw [Finset.sum_image (fun x hx y hy hxy => hrest_inj x hx y hy hxy)]
      calc ∑ f ∈ s, (cB (restrict f)) ^ p * finsuppPowProd (Subtype.val : B → E) (restrict f)
          = ∑ f ∈ s, (c f) ^ p * finsuppPowProd (Subtype.val : ⋃₀ ch → E) f := by
            refine Finset.sum_congr rfl fun f hf => by rw [hcB f hf, hprod_rest f hf]
        _ = 0 := hsum
    have := hBindep (s.image restrict) cB hsumB (restrict e) (Finset.mem_image_of_mem restrict he)
    rwa [hcB e he] at this
  obtain ⟨B, _, hBmax⟩ := zorn_subset_nonempty {B : Set E | IsPIndep B} hzorn ∅ hemp
  have hBindep : IsPIndep B := hBmax.prop
  let Lset : Set E :=
    {y : E | ∃ (s : Finset (B →₀ Fin p)) (c : (B →₀ Fin p) → E),
      y = ∑ e ∈ s, (c e) ^ p * finsuppPowProd (Subtype.val : B → E) e}
  have hL_add : ∀ {x y : E}, x ∈ Lset → y ∈ Lset → x + y ∈ Lset := by
    rintro _ _ ⟨s₁, c₁, rfl⟩ ⟨s₂, c₂, rfl⟩
    let s := s₁ ∪ s₂
    let c : (B →₀ Fin p) → E := fun e =>
      (if e ∈ s₁ then c₁ e else 0) + (if e ∈ s₂ then c₂ e else 0)
    refine ⟨s, c, ?_⟩
    have h1 : ∑ e ∈ s₁, (c₁ e) ^ p * finsuppPowProd (Subtype.val : B → E) e =
        ∑ e ∈ s, (if e ∈ s₁ then c₁ e else 0) ^ p * finsuppPowProd (Subtype.val : B → E) e := by
      rw [← Finset.sum_subset Finset.subset_union_left]
      · refine Finset.sum_congr rfl fun e he => by simp [he]
      · intro e _ he; simp [he, zero_pow hp.ne_zero]
    have h2 : ∑ e ∈ s₂, (c₂ e) ^ p * finsuppPowProd (Subtype.val : B → E) e =
        ∑ e ∈ s, (if e ∈ s₂ then c₂ e else 0) ^ p * finsuppPowProd (Subtype.val : B → E) e := by
      rw [← Finset.sum_subset Finset.subset_union_right]
      · refine Finset.sum_congr rfl fun e he => by simp [he]
      · intro e _ he; simp [he, zero_pow hp.ne_zero]
    rw [h1, h2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    simp only [c, add_pow_char, add_mul]
  have hL_zero : (0 : E) ∈ Lset := ⟨∅, 0, by simp⟩
  have hL_one : (1 : E) ∈ Lset := ⟨{0}, fun _ => 1, by simp [finsuppPowProd_zero]⟩
  have hL_pow_p : ∀ a : E, a ^ p ∈ Lset := fun a =>
    ⟨{0}, fun _ => a, by simp [finsuppPowProd_zero]⟩
  have hL_neg : ∀ {x : E}, x ∈ Lset → -x ∈ Lset := by
    rintro _ ⟨s, c, rfl⟩
    refine ⟨s, fun e => -(c e), ?_⟩
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    by_cases hp2 : p = 2
    · subst hp2
      have h2 : (2 : E) = 0 := CharP.cast_eq_zero E 2
      dsimp only
      rw [neg_sq]
      linear_combination -(c e ^ 2 * finsuppPowProd (Subtype.val : B → E) e) * h2
    · have hodd : Odd p := hp.odd_of_ne_two hp2
      rw [hodd.neg_pow, neg_mul]
  have hL_mul_term : ∀ (a : E) (e₁ : B →₀ Fin p) {y : E}, y ∈ Lset →
      a ^ p * finsuppPowProd (Subtype.val : B → E) e₁ * y ∈ Lset := by
    rintro a e₁ _ ⟨s₂, c₂, rfl⟩
    rw [Finset.mul_sum]
    induction s₂ using Finset.induction_on with
    | empty => simpa using hL_zero
    | @insert e₂ t hnt ih =>
      rw [Finset.sum_insert hnt]
      refine hL_add ?_ ih
      obtain ⟨d, e, he⟩ := finsuppPowProd_mul_reduce (Subtype.val : B → E) e₁ e₂
      refine ⟨{e}, fun _ => a * c₂ e₂ * d, ?_⟩
      rw [Finset.sum_singleton]
      calc a ^ p * finsuppPowProd (Subtype.val : B → E) e₁ *
            ((c₂ e₂) ^ p * finsuppPowProd (Subtype.val : B → E) e₂)
          = (a * c₂ e₂) ^ p * (finsuppPowProd (Subtype.val : B → E) e₁ *
              finsuppPowProd (Subtype.val : B → E) e₂) := by rw [mul_pow]; ring
        _ = (a * c₂ e₂) ^ p * (d ^ p * finsuppPowProd (Subtype.val : B → E) e) := by rw [he]
        _ = (a * c₂ e₂ * d) ^ p * finsuppPowProd (Subtype.val : B → E) e := by
            rw [mul_pow]; ring
  have hL_mul : ∀ {x y : E}, x ∈ Lset → y ∈ Lset → x * y ∈ Lset := by
    rintro _ y ⟨s₁, c₁, rfl⟩ hy
    rw [Finset.sum_mul]
    induction s₁ using Finset.induction_on with
    | empty => simpa using hL_zero
    | @insert e₁ t hnt ih =>
      rw [Finset.sum_insert hnt]
      exact hL_add (hL_mul_term (c₁ e₁) e₁ hy) ih
  have hL_inv : ∀ {x : E}, x ∈ Lset → x⁻¹ ∈ Lset := by
    intro x hx
    by_cases hx0 : x = 0
    · rw [hx0, inv_zero]; exact hL_zero
    · have hpow : ∀ n : ℕ, x ^ n ∈ Lset := by
        intro n
        induction n with
        | zero => simpa using hL_one
        | succ n ih => rw [pow_succ]; exact hL_mul ih hx
      have heq : x⁻¹ = x ^ (p - 1) * (x⁻¹) ^ p := by
        have hp1 : 1 ≤ p := hp.one_le
        rw [inv_pow]
        field_simp [hx0]
        rw [← pow_succ', Nat.sub_add_cancel hp1]
      rw [heq]
      exact hL_mul (hpow (p - 1)) (hL_pow_p x⁻¹)
  let L : Subfield E :=
    { carrier := Lset
      mul_mem' := hL_mul
      one_mem' := hL_one
      add_mem' := hL_add
      zero_mem' := hL_zero
      neg_mem' := hL_neg
      inv_mem' := fun _ hx => hL_inv hx }
  have hL_top : ∀ x : E, x ∈ L := by
    intro x
    by_contra hxL
    have hxB : x ∉ B := fun hxb => hxL <| by
      let e₁ : B →₀ Fin p := Finsupp.single ⟨x, hxb⟩ ⟨1, hp.one_lt⟩
      refine ⟨{e₁}, fun _ => 1, ?_⟩
      simp [e₁, finsuppPowProd, Finsupp.prod_single_index]
    have hCharL : CharP L p := (RingHom.charP_iff_charP L.subtype p).mpr inferInstance
    let uL : L := ⟨x ^ p, hL_pow_p x⟩
    have huL : ∀ y : L, y ^ p ≠ uL := by
      intro y hy
      have h1 : (y : E) ^ p = x ^ p := congr_arg Subtype.val hy
      have h2 : ((y : E) - x) ^ p = 0 := by rw [sub_pow_char, h1, sub_self]
      have h3 : (y : E) = x := sub_eq_zero.mp (eq_zero_of_pow_eq_zero h2)
      exact hxL (h3 ▸ y.2)
    have hIrrL : Irreducible ((X : Polynomial L) ^ p - C uL) :=
      irreducible_X_pow_sub_C_of_not_pth_power hp huL
    have hlin_x : ∀ a : Fin p → L,
        (∑ i : Fin p, (a i : E) * x ^ (i : ℕ)) = 0 → ∀ i : Fin p, a i = 0 := by
      intro a hsum
      let Q : Polynomial L := ∑ i : Fin p, C (a i) * X ^ (i : ℕ)
      have hQeval : (Q.map L.subtype).eval x = 0 := by
        simp only [Q, Polynomial.map_sum, Polynomial.map_mul, map_C, Polynomial.map_pow,
          map_X, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]
        exact hsum
      have hQ0 : Q = 0 := by
        by_contra hne
        have hdeg_lt : Q.natDegree < p := by
          refine lt_of_le_of_lt (natDegree_sum_le _ _) ?_
          rw [Finset.fold_max_lt]
          refine ⟨hp.pos, fun i _ => ?_⟩
          refine lt_of_le_of_lt (le_trans natDegree_mul_le ?_) i.isLt
          simp [natDegree_C]
        have hndvd : ¬ ((X : Polynomial L) ^ p - C uL ∣ Q) := by
          intro hdvd
          have hle := natDegree_le_of_dvd hdvd hne
          have hdegP : ((X : Polynomial L) ^ p - C uL).natDegree = p := by
            rw [natDegree_sub_eq_left_of_natDegree_lt]
            · exact natDegree_X_pow p
            · rw [natDegree_X_pow, natDegree_C]; exact hp.pos
          omega
        obtain ⟨A, D, hAD⟩ := hIrrL.coprime_iff_not_dvd.mpr hndvd
        have h1 := congr_arg (fun G : Polynomial L => (G.map L.subtype).eval x) hAD
        simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_sub,
          Polynomial.map_pow, map_X, map_C, Polynomial.map_one, eval_add, eval_mul,
          eval_sub, eval_pow, eval_X, eval_C, eval_one, hQeval, mul_zero, add_zero] at h1
        have hxp0 : x ^ p - L.subtype uL = 0 := sub_self (x ^ p)
        rw [hxp0, mul_zero] at h1
        exact zero_ne_one h1
      intro i
      have := congr_arg (fun G : Polynomial L => G.coeff (i : ℕ)) hQ0
      simp only [Q, finsetSum_coeff, coeff_zero] at this
      rw [Finset.sum_eq_single i] at this
      · simpa [coeff_C_mul, coeff_X_pow] using this
      · intro j _ hji
        have hne : (j : ℕ) ≠ (i : ℕ) := fun h => hji (Fin.ext h)
        simp [coeff_C_mul, coeff_X_pow, hne.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hIns : IsPIndep (insert x B) := by
      intro s c hsum e he
      let B' : Set E := insert x B
      let xpt : B' := ⟨x, Set.mem_insert x B⟩
      let liftB' : B → B' := fun b => ⟨b.1, Set.mem_insert_of_mem x b.2⟩
      have hliftB'_inj : Function.Injective liftB' := fun a b h =>
        Subtype.ext (congr_arg (Subtype.val : B' → E) h)
      let dropX : (B' →₀ Fin p) → (B →₀ Fin p) := fun f =>
        Finsupp.onFinset (f.support.preimage liftB' hliftB'_inj.injOn)
          (fun b => f (liftB' b))
          (by intro b hb
              rw [Finset.mem_preimage, Finsupp.mem_support_iff]
              exact hb)
      have hfactor : ∀ f : B' →₀ Fin p,
          finsuppPowProd (Subtype.val : B' → E) f =
          finsuppPowProd (Subtype.val : B → E) (dropX f) * x ^ (f xpt : ℕ) := by
        intro f
        unfold finsuppPowProd Finsupp.prod
        have hrest_eq :
            ∏ b ∈ (dropX f).support, (b.1 : E) ^ (dropX f b : ℕ) =
            ∏ b ∈ f.support.erase xpt, (b.1 : E) ^ (f b : ℕ) := by
          refine Finset.prod_nbij liftB' ?_ ?_ ?_ ?_
          · intro b hb
            rw [Finset.mem_erase, Finsupp.mem_support_iff]
            refine ⟨fun h => hxB (by
              have hval : b.1 = x := congr_arg (Subtype.val : B' → E) h
              exact hval ▸ b.2), ?_⟩
            simpa [dropX] using Finsupp.mem_support_iff.mp hb
          · intro a _ b _ hab; exact hliftB'_inj hab
          · intro b hb
            rw [Finset.mem_coe, Finset.mem_erase] at hb
            have hbB : b.1 ∈ B := (Set.mem_insert_iff.mp b.2).resolve_left
              (fun h => hb.1 (Subtype.ext h))
            refine ⟨⟨b.1, hbB⟩, ?_, rfl⟩
            rw [Finset.mem_coe, Finsupp.mem_support_iff]
            simpa [dropX, liftB'] using Finsupp.mem_support_iff.mp hb.2
          · intro b _; simp [dropX, liftB']
        rw [hrest_eq]
        by_cases hmem : xpt ∈ f.support
        · rw [← Finset.mul_prod_erase f.support _ hmem, mul_comm]
        · have h0 : f xpt = 0 := Finsupp.notMem_support_iff.mp hmem
          rw [Finset.erase_eq_of_notMem hmem, h0, Fin.val_zero, pow_zero, mul_one]
      have hdrop_inj : ∀ i : Fin p, ∀ f₁ ∈ s.filter (fun f => f xpt = i),
          ∀ f₂ ∈ s.filter (fun f => f xpt = i), dropX f₁ = dropX f₂ → f₁ = f₂ := by
        intro i f₁ hf₁ f₂ hf₂ heq
        simp only [Finset.mem_filter] at hf₁ hf₂
        refine Finsupp.ext fun b => ?_
        rcases Set.mem_insert_iff.mp b.2 with hbx | hbB
        · have hb : b = xpt := Subtype.ext hbx
          rw [hb, hf₁.2, hf₂.2]
        · have := congr_arg (fun g : B →₀ Fin p => g ⟨b.1, hbB⟩) heq
          simpa [dropX, liftB'] using this
      let coeffI : Fin p → E := fun i =>
        ∑ f ∈ s.filter (fun f => f xpt = i),
          (c f) ^ p * finsuppPowProd (Subtype.val : B → E) (dropX f)
      have hcoeffI_in_L : ∀ i : Fin p, coeffI i ∈ L := by
        intro i
        let si := s.filter (fun f => f xpt = i)
        let ci : (B →₀ Fin p) → E := fun g =>
          if hg : ∃ f ∈ si, dropX f = g then c hg.choose else 0
        refine ⟨si.image dropX, ci, ?_⟩
        rw [Finset.sum_image (fun a ha b hb hab => hdrop_inj i a ha b hb hab)]
        refine Finset.sum_congr rfl fun f hf => ?_
        have hex : ∃ f' ∈ si, dropX f' = dropX f := ⟨f, hf, rfl⟩
        simp only [ci, dif_pos hex]
        rw [hdrop_inj i _ hex.choose_spec.1 f hf hex.choose_spec.2]
      have hsum_grouped : ∑ i : Fin p, coeffI i * x ^ (i : ℕ) = 0 := by
        calc ∑ i : Fin p, coeffI i * x ^ (i : ℕ)
            = ∑ i : Fin p, ∑ f ∈ s.filter (fun f => f xpt = i),
                (c f) ^ p * finsuppPowProd (Subtype.val : B' → E) f := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun f hf => ?_
              simp only [Finset.mem_filter] at hf
              rw [hfactor f, hf.2, mul_assoc]
          _ = ∑ f ∈ s, (c f) ^ p * finsuppPowProd (Subtype.val : B' → E) f :=
              Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _
          _ = 0 := hsum
      have hci0 := hlin_x (fun i => ⟨coeffI i, hcoeffI_in_L i⟩) hsum_grouped (e xpt)
      have hci0' : coeffI (e xpt) = 0 := congr_arg Subtype.val hci0
      let si := s.filter (fun f => f xpt = e xpt)
      let ci : (B →₀ Fin p) → E := fun g =>
        if hg : ∃ f ∈ si, dropX f = g then c hg.choose else 0
      have hci_val : ∀ f ∈ si, ci (dropX f) = c f := by
        intro f hf
        have hex : ∃ f' ∈ si, dropX f' = dropX f := ⟨f, hf, rfl⟩
        simp only [ci, dif_pos hex]
        exact congr_arg c (hdrop_inj (e xpt) _ hex.choose_spec.1 f hf hex.choose_spec.2)
      have hsumB : ∑ g ∈ si.image dropX,
          (ci g) ^ p * finsuppPowProd (Subtype.val : B → E) g = 0 := by
        rw [Finset.sum_image (fun a ha b hb hab => hdrop_inj (e xpt) a ha b hb hab)]
        calc ∑ f ∈ si, (ci (dropX f)) ^ p * finsuppPowProd (Subtype.val : B → E) (dropX f)
            = coeffI (e xpt) := Finset.sum_congr rfl fun f hf => by rw [hci_val f hf]
          _ = 0 := hci0'
      have he_si : e ∈ si := Finset.mem_filter.mpr ⟨he, rfl⟩
      have := hBindep (si.image dropX) ci hsumB (dropX e) (Finset.mem_image_of_mem dropX he_si)
      rwa [hci_val e he_si] at this
    have hsub := hBmax.le_of_ge hIns (Set.subset_insert x B)
    exact hxB (hsub (Set.mem_insert x B))
  have hBindep2 : ∀ (s : Finset (B →₀ Fin (p ^ 2))) (c : (B →₀ Fin (p ^ 2)) → E),
      (∑ e ∈ s, (c e) ^ (p ^ 2) * finsuppPowProd (Subtype.val : B → E) e) = 0 →
      ∀ e ∈ s, c e = 0 := by
    intro s c hsum e he
    let qPart : (B →₀ Fin (p ^ 2)) → (B →₀ Fin p) := fun f =>
      f.mapRange (fun a : Fin (p ^ 2) => ⟨a.val / p, (Nat.div_lt_iff_lt_mul hp.pos).mpr
        (by simpa [sq] using a.isLt)⟩) (by ext; simp)
    let rPart : (B →₀ Fin (p ^ 2)) → (B →₀ Fin p) := fun f =>
      f.mapRange (fun a : Fin (p ^ 2) => ⟨a.val % p, Nat.mod_lt _ hp.pos⟩) (by ext; simp)
    have hsplit : ∀ f : B →₀ Fin (p ^ 2),
        finsuppPowProd (Subtype.val : B → E) f =
        (finsuppPowProd (Subtype.val : B → E) (qPart f)) ^ p *
        finsuppPowProd (Subtype.val : B → E) (rPart f) := by
      intro f
      have hqsub : (qPart f).support ⊆ f.support := Finsupp.support_mapRange
      have hrsub : (rPart f).support ⊆ f.support := Finsupp.support_mapRange
      have hq : finsuppPowProd (Subtype.val : B → E) (qPart f) =
          ∏ b ∈ f.support, (b.1 : E) ^ (qPart f b : ℕ) := by
        unfold finsuppPowProd Finsupp.prod
        exact Finset.prod_subset hqsub fun b _ hb => by
          rw [Finsupp.notMem_support_iff.mp hb]; simp
      have hr : finsuppPowProd (Subtype.val : B → E) (rPart f) =
          ∏ b ∈ f.support, (b.1 : E) ^ (rPart f b : ℕ) := by
        unfold finsuppPowProd Finsupp.prod
        exact Finset.prod_subset hrsub fun b _ hb => by
          rw [Finsupp.notMem_support_iff.mp hb]; simp
      rw [hq, hr, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
      unfold finsuppPowProd Finsupp.prod
      refine Finset.prod_congr rfl fun b _ => ?_
      rw [← pow_mul, ← pow_add]
      simp only [qPart, rPart, Finsupp.mapRange_apply]
      rw [mul_comm]
      exact congr_arg ((b.1 : E) ^ ·) (Nat.div_add_mod (f b : ℕ) p).symm
    have hqr_inj : ∀ f₁ f₂ : B →₀ Fin (p ^ 2),
        qPart f₁ = qPart f₂ → rPart f₁ = rPart f₂ → f₁ = f₂ := by
      intro f₁ f₂ hq hr
      refine Finsupp.ext fun b => Fin.ext ?_
      have h1 : (f₁ b : ℕ) / p = (f₂ b : ℕ) / p := by
        have := congr_arg (fun g : B →₀ Fin p => (g b : ℕ)) hq
        simpa [qPart] using this
      have h2 : (f₁ b : ℕ) % p = (f₂ b : ℕ) % p := by
        have := congr_arg (fun g : B →₀ Fin p => (g b : ℕ)) hr
        simpa [rPart] using this
      have d1 := Nat.div_add_mod (f₁ b : ℕ) p
      have d2 := Nat.div_add_mod (f₂ b : ℕ) p
      rw [← d1, ← d2, h1, h2]
    let innerSum : (B →₀ Fin p) → E := fun r =>
      ∑ f ∈ s.filter (fun f => rPart f = r),
        (c f) ^ p * finsuppPowProd (Subtype.val : B → E) (qPart f)
    have houter : ∑ r ∈ s.image rPart,
        (innerSum r) ^ p * finsuppPowProd (Subtype.val : B → E) r = 0 := by
      have hpow_inner : ∀ r : B →₀ Fin p,
          (innerSum r) ^ p = ∑ f ∈ s.filter (fun f => rPart f = r),
            (c f) ^ (p ^ 2) * (finsuppPowProd (Subtype.val : B → E) (qPart f)) ^ p := by
        intro r
        simp only [innerSum]
        rw [finset_sum_pow_char hp]
        refine Finset.sum_congr rfl fun f _ => ?_
        rw [mul_pow, ← pow_mul, sq]
      calc ∑ r ∈ s.image rPart, (innerSum r) ^ p * finsuppPowProd (Subtype.val : B → E) r
          = ∑ r ∈ s.image rPart, ∑ f ∈ s.filter (fun f => rPart f = r),
              (c f) ^ (p ^ 2) * finsuppPowProd (Subtype.val : B → E) f := by
            refine Finset.sum_congr rfl fun r _ => ?_
            rw [hpow_inner r, Finset.sum_mul]
            refine Finset.sum_congr rfl fun f hf => ?_
            simp only [Finset.mem_filter] at hf
            rw [hsplit f, hf.2, mul_assoc]
        _ = ∑ f ∈ s, (c f) ^ (p ^ 2) * finsuppPowProd (Subtype.val : B → E) f :=
            Finset.sum_fiberwise_of_maps_to (fun f hf => Finset.mem_image_of_mem rPart hf) _
        _ = 0 := hsum
    have hinner0 : innerSum (rPart e) = 0 :=
      hBindep (s.image rPart) innerSum houter (rPart e) (Finset.mem_image_of_mem rPart he)
    let sr := s.filter (fun f => rPart f = rPart e)
    have hq_inj_sr : ∀ f₁ ∈ sr, ∀ f₂ ∈ sr, qPart f₁ = qPart f₂ → f₁ = f₂ := by
      intro f₁ hf₁ f₂ hf₂ hq
      simp only [sr, Finset.mem_filter] at hf₁ hf₂
      exact hqr_inj f₁ f₂ hq (hf₁.2.trans hf₂.2.symm)
    let cq : (B →₀ Fin p) → E := fun q =>
      if hq : ∃ f ∈ sr, qPart f = q then c hq.choose else 0
    have hcq : ∀ f ∈ sr, cq (qPart f) = c f := by
      intro f hf
      have hex : ∃ f' ∈ sr, qPart f' = qPart f := ⟨f, hf, rfl⟩
      simp only [cq, dif_pos hex]
      exact congr_arg c (hq_inj_sr _ hex.choose_spec.1 f hf hex.choose_spec.2)
    have hsumQ : ∑ q ∈ sr.image qPart,
        (cq q) ^ p * finsuppPowProd (Subtype.val : B → E) q = 0 := by
      rw [Finset.sum_image (fun a ha b hb hab => hq_inj_sr a ha b hb hab)]
      calc ∑ f ∈ sr, (cq (qPart f)) ^ p * finsuppPowProd (Subtype.val : B → E) (qPart f)
          = innerSum (rPart e) := Finset.sum_congr rfl fun f hf => by rw [hcq f hf]
        _ = 0 := hinner0
    have he_sr : e ∈ sr := Finset.mem_filter.mpr ⟨he, rfl⟩
    have := hBindep (sr.image qPart) cq hsumQ (qPart e) (Finset.mem_image_of_mem qPart he_sr)
    rwa [hcq e he_sr] at this
  exact ⟨B, fun x => hL_top x, hBindep2⟩

lemma exists_coeff_field_charP {k R : Type} [Field k] [PerfectField k]
    {p : ℕ} (hp : p.Prime) [CharP k p]
    [CommRing R] [Algebra k R] [IsLocalRing R] {l : ℕ} (hl3 : l ≤ 3)
    (hmpow : (IsLocalRing.maximalIdeal R) ^ l = ⊥) :
    ∃ (F : Subalgebra k R),
      (∀ x ∈ F, x ≠ 0 → ∃ y ∈ F, x * y = 1) ∧
      ∀ r : R, ∃ x ∈ F, r - x ∈ IsLocalRing.maximalIdeal R := by
  classical
  have hFactP : Fact p.Prime := ⟨hp⟩
  have hNeZp : NeZero p := ⟨hp.ne_zero⟩
  have hNeZp2 : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
  have hExpK : ExpChar k p := ExpChar.prime hp
  have hPerfK : PerfectRing k p := PerfectField.toPerfectRing p
  have hFrobK : Function.Surjective (fun x : k => x ^ p) :=
    (PerfectRing.bijective_frobenius (R := k) (p := p)).2
  let m := IsLocalRing.maximalIdeal R
  let E := R ⧸ m
  have hmMax : m.IsMaximal := IsLocalRing.maximalIdeal.isMaximal R
  let hFieldE : Field E := Ideal.Quotient.field m
  let π : R →+* E := Ideal.Quotient.mk m
  have hCharR : CharP R p := (RingHom.charP_iff_charP (algebraMap k R) p).mp inferInstance
  have hCharE : CharP E p := (RingHom.charP_iff_charP (π.comp (algebraMap k R)) p).mp inferInstance
  obtain ⟨B, hL_top, hBindep2⟩ := exists_p_basis_charP (E := E) hp
  let bLift : B → R := fun b => Quotient.out b.1
  have hbLift : ∀ b : B, π (bLift b) = b.1 := fun b => Quotient.out_eq b.1
  let Fset : Set R :=
    {x : R | ∃ (s : Finset (B →₀ Fin (p ^ 2))) (c : (B →₀ Fin (p ^ 2)) → R),
      x = ∑ e ∈ s, (c e) ^ (p ^ 2) * finsuppPowProd bLift e}
  have hF_zero : (0 : R) ∈ Fset := ⟨∅, 0, by simp⟩
  have hF_add : ∀ {x y : R}, x ∈ Fset → y ∈ Fset → x + y ∈ Fset := by
    rintro _ _ ⟨s₁, c₁, rfl⟩ ⟨s₂, c₂, rfl⟩
    let s := s₁ ∪ s₂
    let c : (B →₀ Fin (p ^ 2)) → R := fun e =>
      (if e ∈ s₁ then c₁ e else 0) + (if e ∈ s₂ then c₂ e else 0)
    refine ⟨s, c, ?_⟩
    have h1 : ∑ e ∈ s₁, (c₁ e) ^ (p ^ 2) * finsuppPowProd bLift e =
        ∑ e ∈ s, (if e ∈ s₁ then c₁ e else 0) ^ (p ^ 2) * finsuppPowProd bLift e := by
      rw [← Finset.sum_subset Finset.subset_union_left]
      · refine Finset.sum_congr rfl fun e he => by simp [he]
      · intro e _ he; simp [he, zero_pow (pow_ne_zero 2 hp.ne_zero)]
    have h2 : ∑ e ∈ s₂, (c₂ e) ^ (p ^ 2) * finsuppPowProd bLift e =
        ∑ e ∈ s, (if e ∈ s₂ then c₂ e else 0) ^ (p ^ 2) * finsuppPowProd bLift e := by
      rw [← Finset.sum_subset Finset.subset_union_right]
      · refine Finset.sum_congr rfl fun e he => by simp [he]
      · intro e _ he; simp [he, zero_pow (pow_ne_zero 2 hp.ne_zero)]
    rw [h1, h2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    simp only [c, add_pow_char_pow, add_mul]
  have hF_mul_term : ∀ (a : R) (e₁ : B →₀ Fin (p ^ 2)) {y : R}, y ∈ Fset →
      a ^ (p ^ 2) * finsuppPowProd bLift e₁ * y ∈ Fset := by
    rintro a e₁ _ ⟨s₂, c₂, rfl⟩
    rw [Finset.mul_sum]
    induction s₂ using Finset.induction_on with
    | empty => simpa using hF_zero
    | @insert e₂ t hnt ih =>
      rw [Finset.sum_insert hnt]
      refine hF_add ?_ ih
      obtain ⟨d, e, he⟩ := finsuppPowProd_mul_reduce bLift e₁ e₂
      refine ⟨{e}, fun _ => a * c₂ e₂ * d, ?_⟩
      rw [Finset.sum_singleton]
      calc a ^ (p ^ 2) * finsuppPowProd bLift e₁ * ((c₂ e₂) ^ (p ^ 2) * finsuppPowProd bLift e₂)
          = (a * c₂ e₂) ^ (p ^ 2) * (finsuppPowProd bLift e₁ * finsuppPowProd bLift e₂) := by
            rw [mul_pow]; ring
        _ = (a * c₂ e₂) ^ (p ^ 2) * (d ^ (p ^ 2) * finsuppPowProd bLift e) := by rw [he]
        _ = (a * c₂ e₂ * d) ^ (p ^ 2) * finsuppPowProd bLift e := by rw [mul_pow]; ring
  have hF_mul : ∀ {x y : R}, x ∈ Fset → y ∈ Fset → x * y ∈ Fset := by
    rintro _ y ⟨s₁, c₁, rfl⟩ hy
    rw [Finset.sum_mul]
    induction s₁ using Finset.induction_on with
    | empty => simpa using hF_zero
    | @insert e₁ t hnt ih =>
      rw [Finset.sum_insert hnt]
      exact hF_add (hF_mul_term (c₁ e₁) e₁ hy) ih
  have hF_algMap : ∀ a : k, algebraMap k R a ∈ Fset := by
    intro a
    obtain ⟨a₁, ha₁⟩ := hFrobK a
    obtain ⟨a₂, ha₂⟩ := hFrobK a₁
    dsimp only at ha₁ ha₂
    have ha₂_eq : a₂ ^ (p ^ 2) = a := by rw [sq, pow_mul, ha₂, ha₁]
    refine ⟨{0}, fun _ => algebraMap k R a₂, ?_⟩
    rw [Finset.sum_singleton, finsuppPowProd_zero, mul_one, ← map_pow, ha₂_eq]
  let F : Subalgebra k R :=
    { carrier := Fset
      mul_mem' := hF_mul
      add_mem' := hF_add
      algebraMap_mem' := hF_algMap }
  have hF_inter_m : ∀ x ∈ F, x ∈ m → x = 0 := by
    rintro _ ⟨s, c, rfl⟩ hxm
    have hπ0 : π (∑ e ∈ s, (c e) ^ (p ^ 2) * finsuppPowProd bLift e) = 0 :=
      (Ideal.Quotient.eq_zero_iff_mem).mpr hxm
    rw [map_sum] at hπ0
    have hπ0' : ∑ e ∈ s, (π (c e)) ^ (p ^ 2) * finsuppPowProd (Subtype.val : B → E) e = 0 := by
      convert hπ0 using 2 with e
      rw [map_mul, map_pow, finsuppPowProd_map]
      congr 1
      have : π ∘ bLift = Subtype.val := funext hbLift
      rw [this]
    refine Finset.sum_eq_zero fun e he => ?_
    have hce0 : π (c e) = 0 := hBindep2 s (fun f => π (c f)) hπ0' e he
    have hcem : c e ∈ m := Ideal.Quotient.eq_zero_iff_mem.mp hce0
    have hp2_ge : l ≤ p ^ 2 := by
      have hp2 : 2 ≤ p := hp.two_le
      nlinarith
    have hpow0 : (c e) ^ (p ^ 2) = 0 := by
      have h1 : (c e) ^ (p ^ 2) ∈ m ^ (p ^ 2) := Ideal.pow_mem_pow hcem _
      have h2 := Ideal.pow_le_pow_right hp2_ge h1
      rw [hmpow, Submodule.mem_bot] at h2
      exact h2
    rw [hpow0, zero_mul]
  have hπF_pow2 : ∀ a : E, ∃ x ∈ F, π x = a ^ (p ^ 2) := by
    intro a
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective a
    exact ⟨r ^ (p ^ 2), ⟨{0}, fun _ => r, by simp [finsuppPowProd_zero]⟩, map_pow π r (p ^ 2)⟩
  have hπF_B : ∀ b : B, ∃ x ∈ F, π x = b.1 := by
    intro b
    let e₁ : B →₀ Fin (p ^ 2) := Finsupp.single b ⟨1, by have := hp.one_lt; nlinarith⟩
    refine ⟨bLift b, ⟨{e₁}, fun _ => 1, ?_⟩, hbLift b⟩
    simp [e₁, finsuppPowProd, Finsupp.prod_single_index]
  have hπF_add : ∀ {a₁ a₂ : E}, (∃ x ∈ F, π x = a₁) → (∃ x ∈ F, π x = a₂) →
      ∃ x ∈ F, π x = a₁ + a₂ := by
    rintro _ _ ⟨x₁, hx₁, rfl⟩ ⟨x₂, hx₂, rfl⟩
    exact ⟨x₁ + x₂, F.add_mem hx₁ hx₂, map_add π x₁ x₂⟩
  have hπF_mul : ∀ {a₁ a₂ : E}, (∃ x ∈ F, π x = a₁) → (∃ x ∈ F, π x = a₂) →
      ∃ x ∈ F, π x = a₁ * a₂ := by
    rintro _ _ ⟨x₁, hx₁, rfl⟩ ⟨x₂, hx₂, rfl⟩
    exact ⟨x₁ * x₂, F.mul_mem hx₁ hx₂, map_mul π x₁ x₂⟩
  have hπF_prod : ∀ (e : B →₀ Fin p), ∃ x ∈ F, π x = finsuppPowProd (Subtype.val : B → E) e := by
    intro e
    unfold finsuppPowProd Finsupp.prod
    induction e.support using Finset.induction_on with
    | empty => exact ⟨1, F.one_mem, map_one π⟩
    | @insert b t hnt ih =>
      rw [Finset.prod_insert hnt]
      have hbp : ∃ x ∈ F, π x = (b.1 : E) ^ (e b : ℕ) := by
        obtain ⟨xb, hxb, hπb⟩ := hπF_B b
        exact ⟨xb ^ (e b : ℕ), F.pow_mem hxb _, by rw [map_pow, hπb]⟩
      exact hπF_mul hbp ih
  have hπF_pow1 : ∀ y : E, ∃ x ∈ F, π x = y ^ p := by
    intro y
    obtain ⟨s, c, rfl⟩ := hL_top y
    rw [finset_sum_pow_char hp]
    induction s using Finset.induction_on with
    | empty => exact ⟨0, F.zero_mem, map_zero π⟩
    | @insert e t hnt ih =>
      rw [Finset.sum_insert hnt]
      refine hπF_add ?_ ih
      rw [mul_pow, ← pow_mul, ← sq]
      obtain ⟨x₁, hx₁, h₁⟩ := hπF_pow2 (c e)
      obtain ⟨x₂, hx₂, h₂⟩ := hπF_prod e
      exact hπF_mul ⟨x₁, hx₁, h₁⟩ ⟨x₂ ^ p, F.pow_mem hx₂ p, by rw [map_pow, h₂]⟩
  have hπF_surj : ∀ y : E, ∃ x ∈ F, π x = y := by
    intro y
    obtain ⟨s, c, rfl⟩ := hL_top y
    induction s using Finset.induction_on with
    | empty => exact ⟨0, F.zero_mem, map_zero π⟩
    | @insert e t hnt ih =>
      rw [Finset.sum_insert hnt]
      exact hπF_add (hπF_mul (hπF_pow1 (c e)) (hπF_prod e)) ih
  refine ⟨F, ?_, ?_⟩
  · intro x hx hx0
    have hπx : π x ≠ 0 := fun h0 => hx0 (hF_inter_m x hx (Ideal.Quotient.eq_zero_iff_mem.mp h0))
    obtain ⟨y, hy, hπy⟩ := hπF_surj (π x)⁻¹
    refine ⟨y, hy, ?_⟩
    have hsub0 : π (x * y - 1) = 0 := by
      rw [map_sub, map_mul, map_one, hπy, mul_inv_cancel₀ hπx, sub_self]
    have hmem : x * y - 1 ∈ m := Ideal.Quotient.eq_zero_iff_mem.mp hsub0
    exact sub_eq_zero.mp (hF_inter_m (x * y - 1) (F.sub_mem (F.mul_mem hx hy) F.one_mem) hmem)
  · intro r
    obtain ⟨x, hx, hπx⟩ := hπF_surj (π r)
    refine ⟨x, hx, ?_⟩
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, hπx, sub_self]

lemma exists_coeff_field {k R : Type} [Field k] [CommRing R] [Algebra k R]
    [IsLocalRing R] {l : ℕ} (hl1 : 1 ≤ l) (hl3 : l ≤ 3)
    (hmpow : (IsLocalRing.maximalIdeal R) ^ l = ⊥)
    (hperf : l = 1 ∨ PerfectField k) :
    ∃ (F : Type) (_ : Field F) (_ : Algebra k F) (ι : F →ₐ[k] R),
      Function.Injective ι ∧ ∀ r : R, ∃ a : F, r - ι a ∈ IsLocalRing.maximalIdeal R := by
  have hsub : ∃ (S : Subalgebra k R),
      (∀ x ∈ S, x ≠ 0 → ∃ y ∈ S, x * y = 1) ∧
      ∀ r : R, ∃ x ∈ S, r - x ∈ IsLocalRing.maximalIdeal R := by
    rcases hperf with rfl | hP
    · rw [pow_one] at hmpow
      refine ⟨⊤, fun x _ hx0 => ?_,
        fun r => ⟨r, trivial, by rw [sub_self]; exact Submodule.zero_mem _⟩⟩
      have hnm : x ∉ IsLocalRing.maximalIdeal R := by rw [hmpow, Submodule.mem_bot]; exact hx0
      have hu : IsUnit x := by
        by_contra hnu; exact hnm ((IsLocalRing.mem_maximalIdeal x).mpr hnu)
      obtain ⟨u, rfl⟩ := hu
      exact ⟨↑u⁻¹, trivial, Units.mul_inv u⟩
    · obtain ⟨p, hChar⟩ := CharP.exists k
      rcases CharP.char_is_prime_or_zero k p with hp | rfl
      · exact exists_coeff_field_charP hp hl3 hmpow
      · have hcz : CharZero k := CharP.charP_to_charZero k
        exact exists_coeff_field_charZero hl3 hmpow
  obtain ⟨S, hS_field, hS_surj⟩ := hsub
  obtain ⟨F, hFF, hAlgF, ι, hι_inj, hι_range⟩ := subalgebra_exists_field S hS_field
  refine ⟨F, hFF, hAlgF, ι, hι_inj, fun r => ?_⟩
  obtain ⟨x, hx, hrx⟩ := hS_surj r
  have hx' : x ∈ Set.range ι := hι_range.symm ▸ hx
  obtain ⟨a, rfl⟩ := hx'
  exact ⟨a, hrx⟩

/-! ### Section 4b: Embedding `R ↪ TruncPoly K l` for `l ∈ {1, 2, 3}` -/

lemma embed_into_truncPoly_m2_ne_bot {k R F : Type} [Field k] [CommRing R] [Algebra k R]
    [IsLocalRing R] [Field F] [Algebra k F] (ι : F →ₐ[k] R)
    (hF_surj : ∀ r : R, ∃ a : F, r - ι a ∈ IsLocalRing.maximalIdeal R)
    (huniq : ∀ (a₁ a₂ : F) (w₁ w₂ : R),
      w₁ ∈ IsLocalRing.maximalIdeal R → w₂ ∈ IsLocalRing.maximalIdeal R →
      ι a₁ + w₁ = ι a₂ + w₂ → a₁ = a₂ ∧ w₁ = w₂)
    {l : ℕ} (hl3 : l ≤ 3)
    (hmpow : (IsLocalRing.maximalIdeal R) ^ l = ⊥)
    (hltS : ∀ s : LTSeries (Submodule R R), s.length ≤ l)
    (hm2 : (IsLocalRing.maximalIdeal R) ^ 2 ≠ ⊥) :
    ∃ (K : Type) (_ : Field K) (_ : Algebra k K) (f : R →ₐ[k] TruncPoly K l),
      Function.Injective f := by
  let m := IsLocalRing.maximalIdeal R
  have hl3_eq : l = 3 := by
    by_contra hne
    have hle2 : l ≤ 2 := by omega
    have : m ^ 2 ≤ m ^ l := Ideal.pow_le_pow_right hle2
    rw [hmpow, le_bot_iff] at this
    exact hm2 this
  subst hl3_eq
  have hm2_lt_m : m ^ 2 < m := by
    refine lt_of_le_of_ne (Ideal.pow_le_self (by norm_num)) fun heq => ?_
    have hm3 : m ^ 3 = m ^ 2 := by rw [pow_succ, heq, ← sq, heq]
    rw [hmpow] at hm3
    exact hm2 hm3.symm
  obtain ⟨z, hzm, hzn2⟩ := SetLike.exists_of_lt hm2_lt_m
  have hm_lt_top : m < ⊤ := lt_top_iff_ne_top.mpr (IsLocalRing.maximalIdeal.isMaximal R).ne_top
  have hbot_lt_m2 : (⊥ : Ideal R) < m ^ 2 := bot_lt_iff_ne_bot.mpr hm2
  have hspan_z_le : Ideal.span {z} ≤ m := (Ideal.span_singleton_le_iff_mem m).mpr hzm
  have hm_eq : Ideal.span {z} ⊔ m ^ 2 = m := by
    have hle : Ideal.span {z} ⊔ m ^ 2 ≤ m := sup_le hspan_z_le hm2_lt_m.le
    have hlt : m ^ 2 < Ideal.span {z} ⊔ m ^ 2 :=
      lt_of_le_of_ne le_sup_right fun heq =>
        hzn2 (heq ▸ (le_sup_left : Ideal.span {z} ≤ _) (Ideal.subset_span rfl))
    by_contra hne
    have hlt2 : Ideal.span {z} ⊔ m ^ 2 < m := lt_of_le_of_ne hle hne
    let s : LTSeries (Submodule R R) :=
      { length := 4
        toFun := ![⊥, m ^ 2, Ideal.span {z} ⊔ m ^ 2, m, ⊤]
        step := fun i => by fin_cases i <;> assumption }
    have := hltS s
    simp [s] at this
  have hm2_eq : Ideal.span {z ^ 2} = m ^ 2 := by
    refine le_antisymm ((Ideal.span_singleton_le_iff_mem (m ^ 2)).mpr (Ideal.pow_mem_pow hzm 2)) ?_
    have hsq : m ^ 2 = (Ideal.span {z} ⊔ m ^ 2) * (Ideal.span {z} ⊔ m ^ 2) := by
      rw [hm_eq, sq]
    rw [hsq, Ideal.mul_sup, Ideal.sup_mul, Ideal.sup_mul]
    refine sup_le (sup_le ?_ ?_) (sup_le ?_ ?_)
    · rw [Ideal.span_singleton_mul_span_singleton, ← sq]
    · have h1 : m ^ 2 * Ideal.span {z} ≤ m ^ 2 * m := Ideal.mul_mono_right hspan_z_le
      have h2 : m ^ 2 * m = m ^ 3 := (pow_succ m 2).symm
      rw [h2, hmpow] at h1; exact le_trans h1 bot_le
    · have h1 : Ideal.span {z} * m ^ 2 ≤ m * m ^ 2 := Ideal.mul_mono_left hspan_z_le
      have h2 : m * m ^ 2 = m ^ 3 := (pow_succ' m 2).symm
      rw [h2, hmpow] at h1; exact le_trans h1 bot_le
    · have h1 : m ^ 2 * m ^ 2 ≤ m ^ 3 := by
        rw [← pow_add]; exact Ideal.pow_le_pow_right (by norm_num)
      rw [hmpow] at h1; exact le_trans h1 bot_le
  have hz2_ne : z ^ 2 ≠ 0 := by
    intro h0; apply hm2
    rw [← hm2_eq, h0, Ideal.span_singleton_eq_bot.mpr rfl]
  have hz3_eq : z ^ 3 = 0 := by
    have h1 : z ^ 3 ∈ m ^ 3 := Ideal.pow_mem_pow hzm 3
    rw [hmpow, Submodule.mem_bot] at h1; exact h1
  have hz2_m : z ^ 2 ∈ m := Ideal.pow_le_self (by norm_num) (Ideal.pow_mem_pow hzm 2)
  have hdecomp : ∀ r : R, ∃! t : F × F × F,
      r = ι t.1 + ι t.2.1 * z + ι t.2.2 * z ^ 2 := by
    intro r
    obtain ⟨a, hra⟩ := hF_surj r
    have hra' : r - ι a ∈ Ideal.span {z} ⊔ m ^ 2 := hm_eq.symm ▸ hra
    rw [Submodule.mem_sup] at hra'
    obtain ⟨u, hu, v, hv, huv⟩ := hra'
    rw [Ideal.mem_span_singleton] at hu
    obtain ⟨r₁, rfl⟩ := hu
    obtain ⟨b, hrb⟩ := hF_surj r₁
    have hv' : (r₁ - ι b) * z + v ∈ m ^ 2 :=
      (m ^ 2).add_mem (by rw [sq]; exact Ideal.mul_mem_mul hrb hzm) hv
    rw [← hm2_eq, Ideal.mem_span_singleton] at hv'
    obtain ⟨r₂, hr₂⟩ := hv'
    obtain ⟨c, hrc⟩ := hF_surj r₂
    have hr₂_zero : (r₂ - ι c) * z ^ 2 = 0 := by
      have : (r₂ - ι c) * z ^ 2 ∈ m ^ 3 := by
        rw [pow_succ']; exact Ideal.mul_mem_mul hrc (Ideal.pow_mem_pow hzm 2)
      rw [hmpow, Submodule.mem_bot] at this; exact this
    have hrepr : r = ι a + ι b * z + ι c * z ^ 2 := by
      linear_combination -huv + hr₂ + hr₂_zero
    refine ⟨(a, b, c), hrepr, ?_⟩
    rintro ⟨a', b', c'⟩ hr'
    have h1 := huniq a a' (ι b * z + ι c * z ^ 2) (ι b' * z + ι c' * z ^ 2)
      (m.add_mem (Ideal.mul_mem_left m _ hzm) (Ideal.mul_mem_left m _ hz2_m))
      (m.add_mem (Ideal.mul_mem_left m _ hzm) (Ideal.mul_mem_left m _ hz2_m))
      (by linear_combination -hrepr + hr')
    have hb_eq : b = b' := by
      by_contra hne
      have hmul : ι (b - b') * z ^ 2 = 0 := by
        rw [map_sub]
        have := congr_arg (· * z) h1.2
        calc (ι b - ι b') * z ^ 2
            = (ι b * z + ι c * z ^ 2) * z - (ι b' * z + ι c' * z ^ 2) * z -
              (ι c - ι c') * z ^ 3 := by ring
          _ = 0 := by rw [this, hz3_eq]; ring
      apply hz2_ne
      calc z ^ 2 = 1 * z ^ 2 := (one_mul _).symm
        _ = (ι (b - b')⁻¹ * ι (b - b')) * z ^ 2 := by
            rw [← map_mul, inv_mul_cancel₀ (sub_ne_zero.mpr hne), map_one]
        _ = ι (b - b')⁻¹ * (ι (b - b') * z ^ 2) := mul_assoc _ _ _
        _ = 0 := by rw [hmul, mul_zero]
    have hc_eq : c = c' := by
      by_contra hne
      have hmul : ι (c - c') * z ^ 2 = 0 := by
        rw [map_sub]
        have h12 := h1.2
        rw [hb_eq] at h12
        linear_combination h12
      apply hz2_ne
      calc z ^ 2 = 1 * z ^ 2 := (one_mul _).symm
        _ = (ι (c - c')⁻¹ * ι (c - c')) * z ^ 2 := by
            rw [← map_mul, inv_mul_cancel₀ (sub_ne_zero.mpr hne), map_one]
        _ = ι (c - c')⁻¹ * (ι (c - c') * z ^ 2) := mul_assoc _ _ _
        _ = 0 := by rw [hmul, mul_zero]
    exact Prod.ext h1.1.symm (Prod.ext hb_eq.symm hc_eq.symm)
  let cA : R → F := fun r => (hdecomp r).choose.1
  let cB : R → F := fun r => (hdecomp r).choose.2.1
  let cC : R → F := fun r => (hdecomp r).choose.2.2
  have hcABC : ∀ r : R, r = ι (cA r) + ι (cB r) * z + ι (cC r) * z ^ 2 :=
    fun r => (hdecomp r).choose_spec.1
  have hcABC_eq : ∀ r (a b c : F), r = ι a + ι b * z + ι c * z ^ 2 →
      cA r = a ∧ cB r = b ∧ cC r = c := fun r a b c h => by
    have := (hdecomp r).choose_spec.2 (a, b, c) h
    exact ⟨(congr_arg Prod.fst this).symm,
      (congr_arg (fun t => t.2.1) this).symm, (congr_arg (fun t => t.2.2) this).symm⟩
  let φ : R →ₐ[k] TruncPoly F 3 :=
    { toFun := fun r => Ideal.Quotient.mk _ (C (cA r) + C (cB r) * X + C (cC r) * X ^ 2)
      map_one' := by
        obtain ⟨hA, hB, hC⟩ := hcABC_eq 1 1 0 0 (by simp)
        simp [hA, hB, hC]
      map_zero' := by
        obtain ⟨hA, hB, hC⟩ := hcABC_eq 0 0 0 0 (by simp)
        simp [hA, hB, hC]
      map_add' := fun r₁ r₂ => by
        obtain ⟨hA, hB, hC⟩ := hcABC_eq (r₁ + r₂) (cA r₁ + cA r₂) (cB r₁ + cB r₂)
          (cC r₁ + cC r₂) (by
          have h1 := hcABC r₁; have h2 := hcABC r₂
          rw [map_add, map_add, map_add]; linear_combination h1 + h2)
        rw [hA, hB, hC, ← map_add]
        congr 1; simp [map_add]; ring
      map_mul' := fun r₁ r₂ => by
        obtain ⟨hA, hB, hC⟩ := hcABC_eq (r₁ * r₂) (cA r₁ * cA r₂)
          (cA r₁ * cB r₂ + cB r₁ * cA r₂)
          (cA r₁ * cC r₂ + cB r₁ * cB r₂ + cC r₁ * cA r₂) (by
            have h1 := hcABC r₁; have h2 := hcABC r₂
            simp only [map_add, map_mul]
            calc r₁ * r₂
                = (ι (cA r₁) + ι (cB r₁) * z + ι (cC r₁) * z ^ 2) *
                  (ι (cA r₂) + ι (cB r₂) * z + ι (cC r₂) * z ^ 2) := by rw [← h1, ← h2]
              _ = ι (cA r₁) * ι (cA r₂) +
                  (ι (cA r₁) * ι (cB r₂) + ι (cB r₁) * ι (cA r₂)) * z +
                  (ι (cA r₁) * ι (cC r₂) + ι (cB r₁) * ι (cB r₂) +
                    ι (cC r₁) * ι (cA r₂)) * z ^ 2 +
                  (ι (cB r₁) * ι (cC r₂) + ι (cC r₁) * ι (cB r₂) +
                    ι (cC r₁) * ι (cC r₂) * z) * z ^ 3 := by ring
              _ = _ := by rw [hz3_eq, mul_zero, add_zero])
        rw [hA, hB, hC, ← map_mul, Ideal.Quotient.eq, Ideal.mem_span_singleton]
        refine ⟨-(C (cB r₁ * cC r₂ + cC r₁ * cB r₂) + C (cC r₁ * cC r₂) * X), ?_⟩
        simp only [map_add, map_mul]
        ring
      commutes' := fun a => by
        obtain ⟨hA, hB, hC⟩ := hcABC_eq (algebraMap k R a) (algebraMap k F a) 0 0 (by simp)
        simp [hA, hB, hC]; rfl }
  refine ⟨F, inferInstance, inferInstance, φ, fun r₁ r₂ h => ?_⟩
  have hc0 := congr_arg (fun w => truncCoeff w ⟨0, by omega⟩) h
  have hc1 := congr_arg (fun w => truncCoeff w ⟨1, by omega⟩) h
  have hc2 := congr_arg (fun w => truncCoeff w ⟨2, by omega⟩) h
  simp only [φ, AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
    truncCoeff_mk, coeff_add, coeff_C, coeff_C_mul, coeff_X_pow, coeff_X] at hc0 hc1 hc2
  norm_num at hc0 hc1 hc2
  rw [hcABC r₁, hcABC r₂, hc0, hc1, hc2]

lemma embed_into_truncPoly {k R : Type} [Field k] [CommRing R] [Algebra k R]
    {l : ℕ} (hl1 : 1 ≤ l) (hl3 : l ≤ 3) (hR : InArtKL k l R)
    (hperf : l = 1 ∨ PerfectField k) :
    ∃ (K : Type) (_ : Field K) (_ : Algebra k K) (f : R →ₐ[k] TruncPoly K l),
      Function.Injective f := by
  classical
  have hloc : IsLocalRing R := hR.1
  let m := IsLocalRing.maximalIdeal R
  have hmpow : m ^ l = ⊥ := maxIdeal_pow_eq_bot l hR.2.2
  have hltS := (length_le_iff_ltSeries l).mp hR.2.2
  obtain ⟨F, hFF, hAlgF, ι, hι_inj, hF_surj⟩ := exists_coeff_field hl1 hl3 hmpow hperf
  have hF_inter : ∀ a : F, ι a ∈ m → a = 0 := by
    intro a ham
    by_contra ha0
    exact (IsLocalRing.mem_maximalIdeal (ι a)).mp ham ((IsUnit.mk0 a ha0).map ι.toRingHom)
  have huniq : ∀ (a₁ a₂ : F) (w₁ w₂ : R), w₁ ∈ m → w₂ ∈ m →
      ι a₁ + w₁ = ι a₂ + w₂ → a₁ = a₂ ∧ w₁ = w₂ := by
    intro a₁ a₂ w₁ w₂ hw₁ hw₂ heq
    have hdiff : ι (a₁ - a₂) ∈ m := by
      rw [map_sub]
      have : ι a₁ - ι a₂ = w₂ - w₁ := by linear_combination heq
      rw [this]
      exact m.sub_mem hw₂ hw₁
    have ha : a₁ = a₂ := sub_eq_zero.mp (hF_inter (a₁ - a₂) hdiff)
    subst ha
    exact ⟨rfl, by linear_combination heq⟩
  -- Case 1: m = ⊥
  by_cases hm0 : m = ⊥
  · have hbij : ∀ r : R, ∃! a : F, r = ι a := by
      intro r
      obtain ⟨a, hra⟩ := hF_surj r
      change r - ι a ∈ m at hra
      rw [hm0, Submodule.mem_bot, sub_eq_zero] at hra
      exact ⟨a, hra, fun a' ha' => hι_inj (ha'.symm.trans hra)⟩
    let cA : R → F := fun r => (hbij r).choose
    have hcA : ∀ r : R, r = ι (cA r) := fun r => (hbij r).choose_spec.1
    have hcA_eq : ∀ r a, r = ι a → cA r = a := fun r a h => ((hbij r).choose_spec.2 a h).symm
    let φ : R →ₐ[k] TruncPoly F l :=
      { toFun := fun r => Ideal.Quotient.mk _ (C (cA r))
        map_one' := by rw [hcA_eq 1 1 (map_one ι).symm, map_one, map_one]
        map_zero' := by rw [hcA_eq 0 0 (map_zero ι).symm, map_zero, map_zero]
        map_add' := fun r₁ r₂ => by
          rw [hcA_eq (r₁ + r₂) (cA r₁ + cA r₂) (by rw [map_add, ← hcA, ← hcA]), map_add, map_add]
        map_mul' := fun r₁ r₂ => by
          rw [hcA_eq (r₁ * r₂) (cA r₁ * cA r₂) (by rw [map_mul, ← hcA, ← hcA]), map_mul, map_mul]
        commutes' := fun a => by
          rw [hcA_eq (algebraMap k R a) (algebraMap k F a) (ι.commutes a).symm]
          rfl }
    refine ⟨F, hFF, hAlgF, φ, fun r₁ r₂ h => ?_⟩
    have hc := congr_arg (fun z => truncCoeff z ⟨0, hl1⟩) h
    simp only [φ, AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
      truncCoeff_mk, coeff_C_zero] at hc
    rw [hcA r₁, hcA r₂, hc]
  -- Case 2: m ≠ ⊥ and m ^ 2 = ⊥
  · by_cases hm2 : m ^ 2 = ⊥
    · have hl2 : 2 ≤ l := by
        by_contra hlt
        have hl1' : l = 1 := by omega
        rw [hl1', pow_one] at hmpow
        exact hm0 hmpow
      have hmul_mm : ∀ w₁ ∈ m, ∀ w₂ ∈ m, w₁ * w₂ = 0 := fun w₁ hw₁ w₂ hw₂ => by
        have : w₁ * w₂ ∈ m ^ 2 := by rw [sq]; exact Ideal.mul_mem_mul hw₁ hw₂
        rw [hm2, Submodule.mem_bot] at this; exact this
      obtain ⟨x, hxm, hx0⟩ : ∃ x ∈ m, x ≠ 0 := by
        by_contra hall; push Not at hall
        exact hm0 (eq_bot_iff.mpr fun r hr => (Submodule.mem_bot R).mpr (hall r hr))
      have hR_to_F : ∀ (r w : R), w ∈ m → ∃ a : F, r * w = ι a * w := by
        intro r w hw
        obtain ⟨a, hra⟩ := hF_surj r
        exact ⟨a, by linear_combination hmul_mm _ hra w hw⟩
      by_cases hdim1 : ∀ w ∈ m, ∃ b : F, w = ι b * x
      · -- m = F * x (length 2): embed R ↪ TruncPoly F l via a + b*x ↦ a + b*X^(l-1)
        have hdecomp : ∀ r : R, ∃! p : F × F, r = ι p.1 + ι p.2 * x := by
          intro r
          obtain ⟨a, hra⟩ := hF_surj r
          obtain ⟨b, hb⟩ := hdim1 (r - ι a) hra
          refine ⟨(a, b), by linear_combination hb, ?_⟩
          rintro ⟨a', b'⟩ hr'
          have h1 := huniq a a' (ι b * x) (ι b' * x)
            (Ideal.mul_mem_left m _ hxm) (Ideal.mul_mem_left m _ hxm)
            (by linear_combination -hb + hr')
          have hb_eq : b = b' := by
            by_contra hne
            have hsub0 : ι (b - b') * x = 0 := by
              rw [map_sub]; linear_combination h1.2
            have : x = 0 := by
              calc x = 1 * x := (one_mul x).symm
                _ = (ι (b - b')⁻¹ * ι (b - b')) * x := by
                    rw [← map_mul, inv_mul_cancel₀ (sub_ne_zero.mpr hne), map_one]
                _ = ι (b - b')⁻¹ * (ι (b - b') * x) := mul_assoc _ _ _
                _ = 0 := by rw [hsub0, mul_zero]
            exact hx0 this
          exact Prod.ext h1.1.symm hb_eq.symm
        let cA : R → F := fun r => (hdecomp r).choose.1
        let cB : R → F := fun r => (hdecomp r).choose.2
        have hcAB : ∀ r : R, r = ι (cA r) + ι (cB r) * x := fun r => (hdecomp r).choose_spec.1
        have hcAB_eq : ∀ r (a b : F), r = ι a + ι b * x → cA r = a ∧ cB r = b := fun r a b h => by
          have := (hdecomp r).choose_spec.2 (a, b) h
          exact ⟨(congr_arg Prod.fst this).symm, (congr_arg Prod.snd this).symm⟩
        let φ : R →ₐ[k] TruncPoly F l :=
          { toFun := fun r => Ideal.Quotient.mk _ (C (cA r) + C (cB r) * X ^ (l - 1))
            map_one' := by
              obtain ⟨hA, hB⟩ := hcAB_eq 1 1 0 (by simp)
              simp [hA, hB]
            map_zero' := by
              obtain ⟨hA, hB⟩ := hcAB_eq 0 0 0 (by simp)
              simp [hA, hB]
            map_add' := fun r₁ r₂ => by
              obtain ⟨hA, hB⟩ := hcAB_eq (r₁ + r₂) (cA r₁ + cA r₂) (cB r₁ + cB r₂) (by
                have h1 := hcAB r₁; have h2 := hcAB r₂
                rw [map_add, map_add]; linear_combination h1 + h2)
              rw [hA, hB, ← map_add]
              congr 1; simp [map_add]; ring
            map_mul' := fun r₁ r₂ => by
              have hx2 : x * x = 0 := hmul_mm x hxm x hxm
              obtain ⟨hA, hB⟩ := hcAB_eq (r₁ * r₂) (cA r₁ * cA r₂)
                (cA r₁ * cB r₂ + cB r₁ * cA r₂) (by
                have h1 := hcAB r₁; have h2 := hcAB r₂
                rw [map_mul, map_add, map_mul, map_mul]
                calc r₁ * r₂ = (ι (cA r₁) + ι (cB r₁) * x) * (ι (cA r₂) + ι (cB r₂) * x) := by
                      rw [← h1, ← h2]
                  _ = ι (cA r₁) * ι (cA r₂) +
                      (ι (cA r₁) * ι (cB r₂) + ι (cB r₁) * ι (cA r₂)) * x +
                      ι (cB r₁) * ι (cB r₂) * (x * x) := by ring
                  _ = _ := by rw [hx2, mul_zero, add_zero])
              rw [hA, hB, ← map_mul, Ideal.Quotient.eq, Ideal.mem_span_singleton]
              have h2l : l ≤ 2 * (l - 1) := by omega
              refine ⟨-C (cB r₁ * cB r₂) * X ^ (2 * (l - 1) - l), ?_⟩
              have hpow : (X : Polynomial F) ^ (l - 1) * X ^ (l - 1) =
                  X ^ l * X ^ (2 * (l - 1) - l) := by
                rw [← pow_add, ← pow_add, show l - 1 + (l - 1) = 2 * (l - 1) by omega,
                  Nat.add_sub_of_le h2l]
              simp only [map_add, map_mul]
              linear_combination -C (cB r₁) * C (cB r₂) * hpow
            commutes' := fun a => by
              obtain ⟨hA, hB⟩ := hcAB_eq (algebraMap k R a) (algebraMap k F a) 0 (by simp)
              simp [hA, hB]; rfl }
        refine ⟨F, hFF, hAlgF, φ, fun r₁ r₂ h => ?_⟩
        have hc0 := congr_arg (fun z => truncCoeff z ⟨0, hl1⟩) h
        have hcl := congr_arg (fun z => truncCoeff z ⟨l - 1, by omega⟩) h
        simp only [φ, AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
          truncCoeff_mk, coeff_add, coeff_C, coeff_C_mul, coeff_X_pow] at hc0 hcl
        have hne0 : l - 1 ≠ 0 := by omega
        simp only [↓reduceIte, hne0.symm, mul_zero, add_zero, hne0, zero_add, mul_one] at hc0 hcl
        rw [hcAB r₁, hcAB r₂, hc0, hcl]
      · -- m has F-dim ≥ 2, so l = 3 and m = F*x + F*y
        push Not at hdim1
        obtain ⟨y, hym, hy_nspan⟩ := hdim1
        let Ix : Ideal R :=
          { carrier := {v : R | ∃ a : F, v = ι a * x}
            add_mem' := by rintro _ _ ⟨a₁, rfl⟩ ⟨a₂, rfl⟩; exact ⟨a₁ + a₂, by rw [map_add, add_mul]⟩
            zero_mem' := ⟨0, by simp⟩
            smul_mem' := by
              rintro r _ ⟨a, rfl⟩
              obtain ⟨b, hb⟩ := hR_to_F r x hxm
              exact ⟨b * a, by
                change r * (ι a * x) = _
                rw [map_mul]; linear_combination ι a * hb⟩ }
        let Ixy : Ideal R :=
          { carrier := {v : R | ∃ a b : F, v = ι a * x + ι b * y}
            add_mem' := by
              rintro _ _ ⟨a₁, b₁, rfl⟩ ⟨a₂, b₂, rfl⟩
              exact ⟨a₁ + a₂, b₁ + b₂, by rw [map_add, map_add]; ring⟩
            zero_mem' := ⟨0, 0, by simp⟩
            smul_mem' := by
              rintro r _ ⟨a, b, rfl⟩
              obtain ⟨c, hc⟩ := hR_to_F r x hxm
              obtain ⟨d, hd⟩ := hR_to_F r y hym
              exact ⟨c * a, d * b, by
                change r * (ι a * x + ι b * y) = _
                rw [map_mul, map_mul]; linear_combination ι a * hc + ι b * hd⟩ }
        have h0_lt_Ix : (⊥ : Ideal R) < Ix := by
          refine bot_lt_iff_ne_bot.mpr fun h => hx0 ?_
          have hxIx : x ∈ Ix := ⟨1, by simp⟩
          rw [h, Submodule.mem_bot] at hxIx
          exact hxIx
        have hIx_lt_Ixy : Ix < Ixy := by
          refine lt_of_le_of_ne
            (fun v hv => by rcases hv with ⟨a, rfl⟩; exact ⟨a, 0, by simp⟩) fun heq => ?_
          have hmem : y ∈ Ix := heq.symm ▸ ⟨0, 1, by simp⟩
          obtain ⟨a, ha⟩ := hmem
          exact hy_nspan a ha
        have hIxy_le_m : Ixy ≤ m := fun v ⟨a, b, hab⟩ =>
          hab ▸ m.add_mem (Ideal.mul_mem_left m _ hxm) (Ideal.mul_mem_left m _ hym)
        have hm_lt_top : m < ⊤ :=
          lt_top_iff_ne_top.mpr (IsLocalRing.maximalIdeal.isMaximal R).ne_top
        have hIxy_eq_m : Ixy = m := by
          by_contra hne
          have hlt : Ixy < m := lt_of_le_of_ne hIxy_le_m hne
          let s : LTSeries (Submodule R R) :=
            { length := 4
              toFun := ![⊥, Ix, Ixy, m, ⊤]
              step := fun i => by fin_cases i <;> assumption }
          have := hltS s
          simp [s] at this
          omega
        have hl3_eq : l = 3 := by
          let s : LTSeries (Submodule R R) :=
            { length := 3
              toFun := ![⊥, Ix, Ixy, ⊤]
              step := fun i => by
                fin_cases i
                · exact h0_lt_Ix
                · exact hIx_lt_Ixy
                · exact lt_of_le_of_lt hIxy_le_m hm_lt_top }
          have := hltS s
          simp [s] at this
          omega
        subst hl3_eq
        have hlin_xy : ∀ b c : F, ι b * x + ι c * y = 0 → b = 0 ∧ c = 0 := by
          intro b c hbc
          by_cases hc0 : c = 0
          · subst hc0
            simp only [map_zero, zero_mul, add_zero] at hbc
            refine ⟨?_, rfl⟩
            by_contra hb0
            apply hx0
            calc x = 1 * x := (one_mul x).symm
              _ = (ι b⁻¹ * ι b) * x := by rw [← map_mul, inv_mul_cancel₀ hb0, map_one]
              _ = ι b⁻¹ * (ι b * x) := mul_assoc _ _ _
              _ = 0 := by rw [hbc, mul_zero]
          · exfalso
            refine hy_nspan (-(c⁻¹ * b)) ?_
            rw [map_neg, map_mul]
            calc y = 1 * y := (one_mul y).symm
              _ = (ι c⁻¹ * ι c) * y := by rw [← map_mul, inv_mul_cancel₀ hc0, map_one]
              _ = ι c⁻¹ * (ι c * y) := mul_assoc _ _ _
              _ = ι c⁻¹ * (-(ι b * x)) := by congr 1; linear_combination hbc
              _ = -(ι c⁻¹ * ι b) * x := by ring
        have hdecomp : ∀ r : R, ∃! t : F × F × F, r = ι t.1 + ι t.2.1 * x + ι t.2.2 * y := by
          intro r
          obtain ⟨a, hra⟩ := hF_surj r
          have hra' : r - ι a ∈ Ixy := hIxy_eq_m.symm ▸ hra
          obtain ⟨b, c, hbc⟩ := hra'
          refine ⟨(a, b, c), by linear_combination hbc, ?_⟩
          rintro ⟨a', b', c'⟩ hr'
          have h1 := huniq a a' (ι b * x + ι c * y) (ι b' * x + ι c' * y)
            (m.add_mem (Ideal.mul_mem_left m _ hxm) (Ideal.mul_mem_left m _ hym))
            (m.add_mem (Ideal.mul_mem_left m _ hxm) (Ideal.mul_mem_left m _ hym))
            (by linear_combination -hbc + hr')
          have h2 := hlin_xy (b - b') (c - c') (by
            rw [map_sub, map_sub]; linear_combination h1.2)
          exact Prod.ext h1.1.symm (Prod.ext (sub_eq_zero.mp h2.1).symm (sub_eq_zero.mp h2.2).symm)
        let cA : R → F := fun r => (hdecomp r).choose.1
        let cB : R → F := fun r => (hdecomp r).choose.2.1
        let cC : R → F := fun r => (hdecomp r).choose.2.2
        have hcABC : ∀ r : R, r = ι (cA r) + ι (cB r) * x + ι (cC r) * y :=
          fun r => (hdecomp r).choose_spec.1
        have hcABC_eq : ∀ r (a b c : F), r = ι a + ι b * x + ι c * y →
            cA r = a ∧ cB r = b ∧ cC r = c := fun r a b c h => by
          have := (hdecomp r).choose_spec.2 (a, b, c) h
          exact ⟨(congr_arg Prod.fst this).symm,
            (congr_arg (fun t => t.2.1) this).symm, (congr_arg (fun t => t.2.2) this).symm⟩
        let K := RatFunc F
        let hAlgK : Algebra k K := (RatFunc.C.comp (algebraMap k F)).toAlgebra
        let φ : R →ₐ[k] TruncPoly K 3 :=
          { toFun := fun r =>
              Ideal.Quotient.mk _
                (C (RatFunc.C (cA r)) + C (RatFunc.C (cB r) + RatFunc.C (cC r) * RatFunc.X) * X ^ 2)
            map_one' := by
              obtain ⟨hA, hB, hC⟩ := hcABC_eq 1 1 0 0 (by simp)
              simp [hA, hB, hC]
            map_zero' := by
              obtain ⟨hA, hB, hC⟩ := hcABC_eq 0 0 0 0 (by simp)
              simp [hA, hB, hC]
            map_add' := fun r₁ r₂ => by
              obtain ⟨hA, hB, hC⟩ := hcABC_eq (r₁ + r₂) (cA r₁ + cA r₂) (cB r₁ + cB r₂)
                (cC r₁ + cC r₂) (by
                have h1 := hcABC r₁; have h2 := hcABC r₂
                rw [map_add, map_add, map_add]; linear_combination h1 + h2)
              rw [hA, hB, hC, ← map_add]
              congr 1; simp [map_add]; ring
            map_mul' := fun r₁ r₂ => by
              have hxx := hmul_mm x hxm x hxm
              have hxy := hmul_mm x hxm y hym
              have hyy := hmul_mm y hym y hym
              obtain ⟨hA, hB, hC⟩ := hcABC_eq (r₁ * r₂) (cA r₁ * cA r₂)
                (cA r₁ * cB r₂ + cB r₁ * cA r₂) (cA r₁ * cC r₂ + cC r₁ * cA r₂) (by
                  have h1 := hcABC r₁; have h2 := hcABC r₂
                  simp only [map_add, map_mul]
                  calc r₁ * r₂
                      = (ι (cA r₁) + ι (cB r₁) * x + ι (cC r₁) * y) *
                        (ι (cA r₂) + ι (cB r₂) * x + ι (cC r₂) * y) := by rw [← h1, ← h2]
                    _ = ι (cA r₁) * ι (cA r₂) +
                        (ι (cA r₁) * ι (cB r₂) + ι (cB r₁) * ι (cA r₂)) * x +
                        (ι (cA r₁) * ι (cC r₂) + ι (cC r₁) * ι (cA r₂)) * y +
                        ι (cB r₁) * ι (cB r₂) * (x * x) +
                        (ι (cB r₁) * ι (cC r₂) + ι (cC r₁) * ι (cB r₂)) * (x * y) +
                        ι (cC r₁) * ι (cC r₂) * (y * y) := by ring
                    _ = _ := by rw [hxx, hxy, hyy]; ring)
              rw [hA, hB, hC, ← map_mul, Ideal.Quotient.eq, Ideal.mem_span_singleton]
              let u₁ : K := RatFunc.C (cB r₁) + RatFunc.C (cC r₁) * RatFunc.X
              let u₂ : K := RatFunc.C (cB r₂) + RatFunc.C (cC r₂) * RatFunc.X
              refine ⟨-C (u₁ * u₂) * X, ?_⟩
              simp only [map_add, map_mul, u₁, u₂]
              ring
            commutes' := fun a => by
              obtain ⟨hA, hB, hC⟩ := hcABC_eq (algebraMap k R a) (algebraMap k F a) 0 0 (by simp)
              simp [hA, hB, hC]
              rfl }
        refine ⟨K, inferInstance, hAlgK, φ, fun r₁ r₂ h => ?_⟩
        have hc0 := congr_arg (fun z => truncCoeff z ⟨0, by omega⟩) h
        have hc2 := congr_arg (fun z => truncCoeff z ⟨2, by omega⟩) h
        simp only [φ, AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
          truncCoeff_mk, coeff_add, coeff_C, coeff_C_mul, coeff_X_pow] at hc0 hc2
        norm_num at hc0 hc2
        have hA : cA r₁ = cA r₂ := RatFunc.C_injective hc0
        have hBC : RatFunc.C (cB r₁ - cB r₂) + RatFunc.C (cC r₁ - cC r₂) * RatFunc.X = 0 := by
          simp only [map_sub]
          linear_combination hc2
        have hpoly : (algebraMap (Polynomial F) (RatFunc F))
            (C (cB r₁ - cB r₂) + C (cC r₁ - cC r₂) * X) = 0 := by
          simpa [map_add, map_mul, RatFunc.algebraMap_C, RatFunc.algebraMap_X] using hBC
        have hpoly0 : C (cB r₁ - cB r₂) + C (cC r₁ - cC r₂) * X = 0 :=
          (RatFunc.algebraMap_injective F) (by simpa using hpoly)
        have hB : cB r₁ = cB r₂ := sub_eq_zero.mp <| by
          have := congr_arg (fun p : Polynomial F => p.coeff 0) hpoly0
          simpa using this
        have hC : cC r₁ = cC r₂ := sub_eq_zero.mp <| by
          have := congr_arg (fun p : Polynomial F => p.coeff 1) hpoly0
          simpa using this
        rw [hcABC r₁, hcABC r₂, hA, hB, hC]
    -- Case 3: m ^ 2 ≠ ⊥ (so l = 3 and R ≅ TruncPoly F 3)
    · exact embed_into_truncPoly_m2_ne_bot ι hF_surj huniq hl3 hmpow hltS hm2

/-! ### Section 4c: Nullstellensatz specialization to `TruncPoly (AlgebraicClosure k) l` -/

noncomputable def termToMvPoly {k : Type} [Field k] {l : ℕ} (S : Finset ℕ) :
    (t : RingTerm k) → termVars t ⊆ S → Fin l → MvPolynomial (S × Fin l) k
  | .const a, _, r => if r.val = 0 then MvPolynomial.C a else 0
  | .witness n, h, r => MvPolynomial.X (⟨n, h (Finset.mem_singleton_self n)⟩, r)
  | .zero, _, _ => 0
  | .one, _, r => if r.val = 0 then 1 else 0
  | .add t₁ t₂, h, r =>
      termToMvPoly S t₁ (Finset.union_subset_left h) r +
      termToMvPoly S t₂ (Finset.union_subset_right h) r
  | .neg t, h, r => -(termToMvPoly S t h r)
  | .mul t₁ t₂, h, r =>
      ∑ i : Fin l, ∑ j : Fin l,
        if i.val + j.val = r.val then
          termToMvPoly S t₁ (Finset.union_subset_left h) i *
          termToMvPoly S t₂ (Finset.union_subset_right h) j
        else 0

lemma aeval_termToMvPoly {k L : Type} [Field k] [Field L] [Algebra k L]
    {l : ℕ} (S : Finset ℕ) (c : S × Fin l → L) (γ : ℕ → TruncPoly L l)
    (hγ : ∀ (n : ℕ) (hn : n ∈ S) (r : Fin l), truncCoeff (γ n) r = c (⟨n, hn⟩, r)) :
    ∀ (t : RingTerm k) (ht : termVars t ⊆ S) (r : Fin l),
      MvPolynomial.aeval c (termToMvPoly S t ht r) = truncCoeff (t.eval γ) r
  | .const a, _, r => by
      simp only [termToMvPoly, RingTerm.eval]
      have hC : algebraMap k (TruncPoly L l) a = Ideal.Quotient.mk _ (C (algebraMap k L a)) := rfl
      rw [hC, truncCoeff_mk, coeff_C]
      split_ifs <;> simp
  | .witness n, ht, r => by
      simp only [termToMvPoly, RingTerm.eval, MvPolynomial.aeval_X]
      exact (hγ n (ht (Finset.mem_singleton_self n)) r).symm
  | .zero, _, r => by
      simp only [termToMvPoly, RingTerm.eval, map_zero]
      change 0 = (0 : Polynomial L).coeff r.val; simp
  | .one, _, r => by
      simp only [termToMvPoly, RingTerm.eval]
      change MvPolynomial.aeval c (if r.val = 0 then 1 else 0) = (1 : Polynomial L).coeff r.val
      rw [coeff_one]
      split_ifs <;> simp
  | .add t₁ t₂, ht, r => by
      simp only [termToMvPoly, RingTerm.eval, map_add]
      rw [aeval_termToMvPoly S c γ hγ t₁ _ r, aeval_termToMvPoly S c γ hγ t₂ _ r]
      exact (congr_fun ((truncPolyLinearEquiv L l).map_add (t₁.eval γ) (t₂.eval γ)) r).symm
  | .neg t, ht, r => by
      have ht' : termVars t ⊆ S := ht
      simp only [termToMvPoly, RingTerm.eval, map_neg]
      rw [aeval_termToMvPoly S c γ hγ t ht' r]
      exact (congr_fun ((truncPolyLinearEquiv L l).map_neg (t.eval γ)) r).symm
  | .mul t₁ t₂, ht, r => by
      simp only [termToMvPoly, RingTerm.eval, map_sum]
      rw [truncPoly_coeff_mul]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      split_ifs
      · rw [map_mul, aeval_termToMvPoly S c γ hγ t₁ _ i, aeval_termToMvPoly S c γ hγ t₂ _ j]
      · exact map_zero _

lemma realize_in_algClosure_truncPoly {k : Type} [Field k] {l : ℕ} (hl1 : 1 ≤ l) (hl3 : l ≤ 3)
    (hperf : l = 1 ∨ PerfectField k) {p : Set (RingLit k)} (hp : IsCondition k l p) :
    ∃ β : ℕ → TruncPoly (AlgebraicClosure k) l, ∀ φ ∈ p, φ.Holds β := by
  classical
  obtain ⟨hp_fin, R, hCR, hAlg, α, hR, hα⟩ := hp
  obtain ⟨K, hFK, hAlgK, f, hf_inj⟩ := embed_into_truncPoly hl1 hl3 hR hperf
  let α' : ℕ → TruncPoly K l := f ∘ α
  have hα' : ∀ φ ∈ p, φ.Holds α' := fun φ hφ => (holds_map_algHom_inj f hf_inj α φ).mpr (hα φ hφ)
  let S : Finset ℕ := hp_fin.toFinset.biUnion litVars
  have hsub_lit : ∀ φ ∈ p, litVars φ ⊆ S := fun φ hφ =>
    Finset.subset_biUnion_of_mem litVars (hp_fin.mem_toFinset.mpr hφ)
  let cK : S × Fin l → K := fun x => truncCoeff (α' x.1.1) x.2
  have hcK : ∀ (n : ℕ) (hn : n ∈ S) (r : Fin l), truncCoeff (α' n) r = cK (⟨n, hn⟩, r) :=
    fun _ _ _ => rfl
  let eqPolys : Set (MvPolynomial (S × Fin l) k) :=
    {P | ∃ (t₁ t₂ : RingTerm k) (hmem : RingLit.eq t₁ t₂ ∈ p) (r : Fin l),
      P = termToMvPoly S t₁ (Finset.union_subset_left (hsub_lit _ hmem)) r -
          termToMvPoly S t₂ (Finset.union_subset_right (hsub_lit _ hmem)) r}
  let I : Ideal (MvPolynomial (S × Fin l) k) := Ideal.span eqPolys
  have hcK_I : ∀ P ∈ I, MvPolynomial.aeval cK P = 0 := by
    intro P hP
    induction hP using Submodule.span_induction with
    | mem Q hQ =>
      rcases hQ with ⟨t₁, t₂, hmem, r, rfl⟩
      rw [map_sub, aeval_termToMvPoly S cK α' hcK, aeval_termToMvPoly S cK α' hcK]
      have heq : t₁.eval α' = t₂.eval α' := hα' _ hmem
      rw [heq, sub_self]
    | zero => exact map_zero _
    | add Q₁ Q₂ _ _ ih₁ ih₂ => rw [map_add, ih₁, ih₂, add_zero]
    | smul A Q _ ih => rw [smul_eq_mul, map_mul, ih, mul_zero]
  have hne_coord : ∀ φ ∈ hp_fin.toFinset,
      ∃ G : MvPolynomial (S × Fin l) k, MvPolynomial.aeval cK G ≠ 0 ∧
        ∀ (t₁ t₂ : RingTerm k), φ = .ne t₁ t₂ →
          ∀ (a : S × Fin l → AlgebraicClosure k),
            MvPolynomial.aeval a G ≠ 0 →
            ∃ (hmem : RingLit.ne t₁ t₂ ∈ p) (r : Fin l),
              MvPolynomial.aeval a
                (termToMvPoly S t₁ (Finset.union_subset_left (hsub_lit _ hmem)) r) ≠
              MvPolynomial.aeval a
                (termToMvPoly S t₂ (Finset.union_subset_right (hsub_lit _ hmem)) r) := by
    intro φ hφ
    have hφp : φ ∈ p := hp_fin.mem_toFinset.mp hφ
    cases φ with
    | eq _ _ =>
      exact ⟨1, by simp, fun _ _ h => nomatch h⟩
    | ne t₁ t₂ =>
      have hne : t₁.eval α' ≠ t₂.eval α' := hα' _ hφp
      have hex_r : ∃ r : Fin l, truncCoeff (t₁.eval α') r ≠ truncCoeff (t₂.eval α') r := by
        by_contra hall; push Not at hall
        exact hne ((truncPolyLinearEquiv K l).injective (funext hall))
      obtain ⟨r, hr⟩ := hex_r
      let G := termToMvPoly S t₁ (Finset.union_subset_left (hsub_lit _ hφp)) r -
               termToMvPoly S t₂ (Finset.union_subset_right (hsub_lit _ hφp)) r
      refine ⟨G, ?_, fun u₁ u₂ hu a ha => ?_⟩
      · rw [map_sub, aeval_termToMvPoly S cK α' hcK, aeval_termToMvPoly S cK α' hcK]
        exact sub_ne_zero.mpr hr
      · cases hu
        refine ⟨hφp, r, ?_⟩
        rw [map_sub] at ha
        exact sub_ne_zero.mp ha
  choose Gfun hG_ne hG_spec using hne_coord
  let Gprod : MvPolynomial (S × Fin l) k :=
    ∏ φ ∈ hp_fin.toFinset.attach, Gfun φ.1 φ.2
  have hGprod_ne : MvPolynomial.aeval cK Gprod ≠ 0 := by
    rw [map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun φ _ => hG_ne φ.1 φ.2
  have hGprod_nrad : Gprod ∉ I.radical := by
    intro hrad
    rw [Ideal.mem_radical_iff] at hrad
    obtain ⟨m, hm⟩ := hrad
    have := hcK_I (Gprod ^ m) hm
    rw [map_pow] at this
    exact hGprod_ne (eq_zero_of_pow_eq_zero this)
  rw [← MvPolynomial.vanishingIdeal_zeroLocus_eq_radical (K := AlgebraicClosure k) I] at hGprod_nrad
  have hex_a : ∃ a ∈ MvPolynomial.zeroLocus (AlgebraicClosure k) I,
      MvPolynomial.aeval a Gprod ≠ 0 := by
    by_contra hall; push Not at hall
    apply hGprod_nrad
    intro a ha
    exact hall a ha
  obtain ⟨a, ha_zero, ha_G⟩ := hex_a
  let β : ℕ → TruncPoly (AlgebraicClosure k) l :=
    fun n => if hn : n ∈ S then truncMk (fun r => a (⟨n, hn⟩, r)) else 0
  have hβ_coeff : ∀ (n : ℕ) (hn : n ∈ S) (r : Fin l),
      truncCoeff (β n) r = a (⟨n, hn⟩, r) := by
    intro n hn r
    simp only [β, dif_pos hn]
    exact congr_fun ((truncPolyLinearEquiv (AlgebraicClosure k) l).right_inv _) r
  refine ⟨β, fun φ hφ => ?_⟩
  cases φ with
  | eq t₁ t₂ =>
    apply (truncPolyLinearEquiv (AlgebraicClosure k) l).injective
    ext r
    change truncCoeff (t₁.eval β) r = truncCoeff (t₂.eval β) r
    rw [← aeval_termToMvPoly S a β hβ_coeff t₁ (Finset.union_subset_left (hsub_lit _ hφ)) r,
        ← aeval_termToMvPoly S a β hβ_coeff t₂ (Finset.union_subset_right (hsub_lit _ hφ)) r]
    have hmemI : termToMvPoly S t₁ (Finset.union_subset_left (hsub_lit _ hφ)) r -
        termToMvPoly S t₂ (Finset.union_subset_right (hsub_lit _ hφ)) r ∈ I :=
      Ideal.subset_span ⟨t₁, t₂, hφ, r, rfl⟩
    have h0 : MvPolynomial.aeval a _ = 0 := ha_zero _ hmemI
    rw [map_sub] at h0
    exact sub_eq_zero.mp h0
  | ne t₁ t₂ =>
    have hφfin : RingLit.ne t₁ t₂ ∈ hp_fin.toFinset := hp_fin.mem_toFinset.mpr hφ
    have hGa : MvPolynomial.aeval a (Gfun _ hφfin) ≠ 0 := by
      rw [map_prod] at ha_G
      exact Finset.prod_ne_zero_iff.mp ha_G ⟨_, hφfin⟩ (Finset.mem_attach _ _)
    obtain ⟨_, r, hr⟩ := hG_spec _ hφfin t₁ t₂ rfl a hGa
    intro heq
    apply hr
    rw [aeval_termToMvPoly S a β hβ_coeff, aeval_termToMvPoly S a β hβ_coeff, heq]

/-! ### Section 4d: Winning strategy for `TruncPoly (AlgebraicClosure k) l` and main theorem -/

lemma compilesTo_of_algEquiv {k M N : Type} [Field k] [CommRing M] [Algebra k M]
    [CommRing N] [Algebra k N] {D : Set (RingLit k)}
    (h : CompilesTo k D M) (e : M ≃ₐ[k] N) : CompilesTo k D N := by
  obtain ⟨α, hsurj, hdiag⟩ := h
  refine ⟨e ∘ α, e.surjective.comp hsurj, fun φ => ?_⟩
  rw [hdiag φ]
  exact (holds_map_algHom_inj e.toAlgHom e.injective α φ).symm

lemma enforceable_of_algEquiv {k M N : Type} [Field k] [CommRing M] [Algebra k M]
    [CommRing N] [Algebra k N] {l : ℕ}
    (h : IsEnforceableModel k l M) (e : M ≃ₐ[k] N) : IsEnforceableModel k l N := by
  obtain ⟨σ, hσ, hw⟩ := h
  exact ⟨σ, hσ, fun play hleg hfol => compilesTo_of_algEquiv (hw play hleg hfol) e⟩

noncomputable def truncCoeffZeroAlgHom {k K : Type} [Field k] [Field K] [Algebra k K]
    {l : ℕ} (hl : 1 ≤ l) : TruncPoly K l →ₐ[k] K where
  toFun x := truncCoeff x ⟨0, hl⟩
  map_one' := by
    change (1 : Polynomial K).coeff 0 = 1
    simp
  map_mul' x y := by
    rw [truncPoly_coeff_mul]
    rw [Finset.sum_eq_single ⟨0, hl⟩]
    · rw [Finset.sum_eq_single ⟨0, hl⟩]
      · simp
      · intro j _ hj
        have hj0 : j.val ≠ 0 := fun h => hj (Fin.ext h)
        simp [hj0]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro i _ hi
      refine Finset.sum_eq_zero fun j _ => ?_
      have hi0 : i.val ≠ 0 := fun h => hi (Fin.ext h)
      simp [hi0]
    · intro h; exact absurd (Finset.mem_univ _) h
  map_zero' := by
    change (0 : Polynomial K).coeff 0 = 0
    simp
  map_add' x y :=
    congr_fun ((truncPolyLinearEquiv K l).map_add x y) ⟨0, hl⟩
  commutes' a := by
    change truncCoeff (Ideal.Quotient.mk _ (C (algebraMap k K a))) ⟨0, hl⟩ = algebraMap k K a
    rw [truncCoeff_mk, coeff_C_zero]

noncomputable def truncPolyOneAlgEquiv (k K : Type) [Field k] [Field K] [Algebra k K] :
    TruncPoly K 1 ≃ₐ[k] K :=
  AlgEquiv.ofBijective (truncCoeffZeroAlgHom (k := k) (K := K) (l := 1) le_rfl)
    ⟨fun x y h => by
      apply (truncPolyLinearEquiv K 1).injective
      ext i
      have hi : i = ⟨0, zero_lt_one⟩ := Fin.ext (by omega)
      subst hi
      exact h,
     fun a => ⟨Ideal.Quotient.mk _ (C a), by
       change truncCoeff (Ideal.Quotient.mk _ (C a)) ⟨0, zero_lt_one⟩ = a
       rw [truncCoeff_mk, coeff_C_zero]⟩⟩

lemma truncPoly_pow_eq_zero_of_coeff_zero {K : Type} [Field K] {l : ℕ} (hl : 1 ≤ l)
    {x : TruncPoly K l} (h0 : truncCoeff x ⟨0, hl⟩ = 0) : x ^ l = 0 := by
  obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [truncCoeff_mk] at h0
  have hdvd : (X : Polynomial K) ∣ P := Polynomial.X_dvd_iff.mpr h0
  rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  exact pow_dvd_pow_of_dvd hdvd l

lemma truncPoly_dvd_of_coeff_one_ne_zero {K : Type} [Field K] {l : ℕ} (hl2 : 2 ≤ l)
    {w z : TruncPoly K l}
    (hw0 : truncCoeff w ⟨0, by omega⟩ = 0)
    (hw1 : truncCoeff w ⟨1, by omega⟩ ≠ 0)
    (hz0 : truncCoeff z ⟨0, by omega⟩ = 0) :
    ∃ u : TruncPoly K l, z = u * w := by
  obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective w
  obtain ⟨Q, rfl⟩ := Ideal.Quotient.mk_surjective z
  rw [truncCoeff_mk] at hw0 hw1 hz0
  obtain ⟨P₁, hP⟩ := Polynomial.X_dvd_iff.mpr hw0
  obtain ⟨Q₁, hQ⟩ := Polynomial.X_dvd_iff.mpr hz0
  have hP₁0 : P₁.coeff 0 ≠ 0 := by
    have : P.coeff 1 = P₁.coeff 0 := by rw [hP, coeff_X_mul]
    rwa [← this]
  let I : Ideal (Polynomial K) := Ideal.span {(X : Polynomial K) ^ l}
  have huP₁ : IsUnit (Ideal.Quotient.mk I P₁) := by
    rw [truncPoly_isUnit_iff (by omega), truncCoeff_mk]
    exact hP₁0
  obtain ⟨v, hv⟩ := huP₁
  refine ⟨Ideal.Quotient.mk I Q₁ * ↑v⁻¹, ?_⟩
  calc Ideal.Quotient.mk I Q
      = Ideal.Quotient.mk I Q₁ * Ideal.Quotient.mk I X := by
          rw [hQ, map_mul, mul_comm]
    _ = Ideal.Quotient.mk I Q₁ * Ideal.Quotient.mk I X * 1 := (mul_one _).symm
    _ = Ideal.Quotient.mk I Q₁ * Ideal.Quotient.mk I X * (↑v⁻¹ * ↑v) := by
          rw [Units.inv_mul]
    _ = (Ideal.Quotient.mk I Q₁ * ↑v⁻¹) * (Ideal.Quotient.mk I X * Ideal.Quotient.mk I P₁) := by
          rw [hv]; ring
    _ = (Ideal.Quotient.mk I Q₁ * ↑v⁻¹) * Ideal.Quotient.mk I P := by
          rw [← map_mul, ← hP]

lemma truncPoly_coeff_zero_one_of_nilp {K : Type} [Field K] {l : ℕ}
    (hl2 : 2 ≤ l) (hl3 : l ≤ 3) {w : TruncPoly K l}
    (hne : w ^ (l - 1) ≠ 0) (heq : w ^ l = 0) :
    truncCoeff w ⟨0, by omega⟩ = 0 ∧ truncCoeff w ⟨1, by omega⟩ ≠ 0 := by
  have h0 : truncCoeff w ⟨0, by omega⟩ = 0 := by
    have hmap := congr_arg (truncCoeffZeroAlgHom (k := K) (K := K) (by omega)) heq
    rw [map_pow, map_zero] at hmap
    exact eq_zero_of_pow_eq_zero hmap
  refine ⟨h0, fun h1 => ?_⟩
  obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective w
  rw [truncCoeff_mk] at h0 h1
  obtain ⟨P₁, hP⟩ := Polynomial.X_dvd_iff.mpr h0
  have hP₁0 : P₁.coeff 0 = 0 := by
    have : P.coeff 1 = P₁.coeff 0 := by rw [hP, coeff_X_mul]
    rwa [← this]
  obtain ⟨P₂, hP₁⟩ := Polynomial.X_dvd_iff.mpr hP₁0
  have hX2 : (X : Polynomial K) ^ 2 ∣ P := ⟨P₂, by rw [hP, hP₁, sq, mul_assoc]⟩
  have hl_cases : l = 2 ∨ l = 3 := by omega
  rcases hl_cases with rfl | rfl
  · apply hne
    rw [pow_one, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    exact hX2
  · apply hne
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    have h4 : (X : Polynomial K) ^ 4 ∣ P ^ 2 := by
      have := pow_dvd_pow_of_dvd hX2 2
      rwa [← pow_mul] at this
    exact dvd_trans (pow_dvd_pow X (by norm_num : 3 ≤ 4)) h4

noncomputable def polyToTerm {k : Type} [Semiring k] (f : Polynomial k) (t : RingTerm k) :
    RingTerm k :=
  termSum (f.support.toList.map fun i => .mul (.const (f.coeff i)) (termPow t i))

lemma eval_polyToTerm {k R : Type} [Field k] [CommRing R] [Algebra k R]
    (α : ℕ → R) (f : Polynomial k) (t : RingTerm k) :
    (polyToTerm f t).eval α = Polynomial.aeval (t.eval α) f := by
  rw [polyToTerm, eval_termSum, List.map_map, list_sum_map_toList]
  simp only [Function.comp_def, RingTerm.eval, eval_termPow, Polynomial.aeval_def,
    Polynomial.eval₂_eq_sum, Polynomial.sum_def]

def polyListToTerm {k : Type} (t : RingTerm k) : List ℕ → RingTerm k
  | [] => .zero
  | n :: ns => .add (.witness n) (.mul t (polyListToTerm t ns))

def monicListToTerm {k : Type} (L : List ℕ) (t : RingTerm k) : RingTerm k :=
  .add (termPow t L.length) (polyListToTerm t L)

noncomputable def polyListToPoly {E : Type*} [Semiring E] (α : ℕ → E) : List ℕ → Polynomial E
  | [] => 0
  | n :: ns => C (α n) + X * polyListToPoly α ns

noncomputable def monicListToPoly {E : Type*} [Semiring E] (α : ℕ → E) (L : List ℕ) :
    Polynomial E :=
  X ^ L.length + polyListToPoly α L

lemma eval_polyListToTerm {k R E : Type} [CommSemiring k] [CommRing R] [Algebra k R]
    [CommRing E] (π : R →+* E) (α : ℕ → R) (t : RingTerm k) :
    ∀ L : List ℕ,
      π ((polyListToTerm t L).eval α) = (polyListToPoly (π ∘ α) L).eval (π (t.eval α))
  | [] => by simp [polyListToTerm, polyListToPoly, RingTerm.eval]
  | n :: ns => by
      simp [polyListToTerm, polyListToPoly, RingTerm.eval, eval_polyListToTerm π α t ns]

lemma eval_monicListToTerm {k R E : Type} [CommSemiring k] [CommRing R] [Algebra k R]
    [CommRing E] (π : R →+* E) (α : ℕ → R) (t : RingTerm k) (L : List ℕ) :
    π ((monicListToTerm L t).eval α) = (monicListToPoly (π ∘ α) L).eval (π (t.eval α)) := by
  simp [monicListToTerm, monicListToPoly, RingTerm.eval, eval_termPow, eval_polyListToTerm]

lemma coeff_polyListToPoly {E : Type*} [Semiring E] (α : ℕ → E) :
    ∀ (L : List ℕ) (j : ℕ),
      (polyListToPoly α L).coeff j = if h : j < L.length then α L[j] else 0
  | [], j => by simp [polyListToPoly]
  | n :: ns, 0 => by simp [polyListToPoly]
  | n :: ns, j + 1 => by
      simp only [polyListToPoly, coeff_add, coeff_C, Nat.add_eq_zero_iff, one_ne_zero, and_false,
        ↓reduceIte, zero_add, coeff_X_mul, coeff_polyListToPoly α ns j, List.length_cons]
      by_cases h : j < ns.length
      · have h' : j + 1 < ns.length + 1 := Nat.succ_lt_succ h
        rw [dif_pos h, dif_pos h']
        rfl
      · have h' : ¬ (j + 1 < ns.length + 1) := fun hc => h (Nat.lt_of_succ_lt_succ hc)
        rw [dif_neg h, dif_neg h']

lemma monicListToPoly_monic_and_deg {E : Type*} [Semiring E] [Nontrivial E]
    (α : ℕ → E) (L : List ℕ) :
    (monicListToPoly α L).Monic ∧ (monicListToPoly α L).natDegree = L.length := by
  have hcoeff : ∀ j, (monicListToPoly α L).coeff j =
      (if j = L.length then 1 else 0) + (if h : j < L.length then α L[j] else 0) := by
    intro j
    rw [monicListToPoly, coeff_add, coeff_X_pow, coeff_polyListToPoly]
  have hlead : (monicListToPoly α L).coeff L.length = 1 := by
    rw [hcoeff L.length]; simp
  have hdeg_le : (monicListToPoly α L).natDegree ≤ L.length := by
    refine natDegree_le_iff_coeff_eq_zero.mpr fun j hj => ?_
    rw [hcoeff j]
    have h1 : j ≠ L.length := by omega
    have h2 : ¬ (j < L.length) := by omega
    simp [h1, h2]
  have hdeg_ge : L.length ≤ (monicListToPoly α L).natDegree :=
    le_natDegree_of_ne_zero (by rw [hlead]; exact one_ne_zero)
  have hdeg : (monicListToPoly α L).natDegree = L.length := le_antisymm hdeg_le hdeg_ge
  exact ⟨by rw [Monic, leadingCoeff, hdeg, hlead], hdeg⟩

lemma exists_monicListToPoly_eq {E : Type*} [Semiring E] [Nontrivial E]
    {α : ℕ → E} (hsurj : Function.Surjective α)
    {P : Polynomial E} (hmon : P.Monic) :
    ∃ L : List ℕ, L.length = P.natDegree ∧ monicListToPoly α L = P := by
  classical
  let L : List ℕ := List.ofFn (fun i : Fin P.natDegree => (hsurj (P.coeff i.val)).choose)
  have hLlen : L.length = P.natDegree := List.length_ofFn
  refine ⟨L, hLlen, ?_⟩
  ext j
  rw [monicListToPoly, coeff_add, coeff_X_pow, coeff_polyListToPoly]
  by_cases hlt : j < P.natDegree
  · have hne : j ≠ L.length := by omega
    have hltL : j < L.length := by omega
    simp only [hne, ↓reduceIte, zero_add, dif_pos hltL]
    have hget : L[j]'hltL = (hsurj (P.coeff j)).choose := by
      simp [L]
    rw [hget]
    exact (hsurj (P.coeff j)).choose_spec
  · by_cases heq : j = P.natDegree
    · subst heq
      have heqL : P.natDegree = L.length := hLlen.symm
      simp only [heqL, ↓reduceIte, lt_irrefl, ↓reduceDIte, add_zero]
      rw [hLlen]
      exact hmon.leadingCoeff.symm
    · have hgt : P.natDegree < j := by omega
      have hneL : j ≠ L.length := by omega
      have hnl : ¬ (j < L.length) := by omega
      simp only [hneL, ↓reduceIte, hnl, ↓reduceDIte, add_zero]
      exact (coeff_eq_zero_of_natDegree_lt hgt).symm

lemma lt_foldr_max_succ : ∀ (L : List ℕ) (n : ℕ), n ∈ L → n < L.foldr max 0 + 1
  | [], _, h => nomatch h
  | a :: as, n, h => by
      simp only [List.mem_cons] at h
      simp only [List.foldr_cons]
      rcases h with rfl | h
      · exact Nat.lt_succ_of_le (le_max_left _ _)
      · have ih := lt_foldr_max_succ as n h
        exact lt_of_lt_of_le ih (Nat.succ_le_succ (le_max_right _ _))

lemma polyListToTerm_congr {k R : Type} [CommSemiring k] [CommRing R] [Algebra k R]
    {α β : ℕ → R} (t : RingTerm k) :
    ∀ (L : List ℕ), (∀ n ∈ L, α n = β n) → t.eval α = t.eval β →
      (polyListToTerm t L).eval α = (polyListToTerm t L).eval β
  | [], _, _ => rfl
  | n :: ns, hL, ht => by
      simp only [polyListToTerm, RingTerm.eval]
      rw [hL n (List.mem_cons_self), ht,
        polyListToTerm_congr t ns (fun m hm => hL m (List.mem_cons_of_mem _ hm)) ht]

def termDepth {k : Type} : RingTerm k → ℕ
  | .const _ | .witness _ | .zero | .one => 0
  | .neg t => termDepth t + 1
  | .add t₁ t₂ | .mul t₁ t₂ => max (termDepth t₁) (termDepth t₂) + 1

lemma countable_ringTerm_depth {k : Type} [Countable k] :
    ∀ d : ℕ, Countable {t : RingTerm k // termDepth t ≤ d}
  | 0 => by
      let f : {t : RingTerm k // termDepth t ≤ 0} → k ⊕ ℕ ⊕ Bool := fun ⟨t, ht⟩ =>
        match t, ht with
        | .const a, _ => Sum.inl a
        | .witness n, _ => Sum.inr (Sum.inl n)
        | .zero, _ => Sum.inr (Sum.inr false)
        | .one, _ => Sum.inr (Sum.inr true)
        | .neg t, h => False.elim (Nat.not_succ_le_zero _ h)
        | .add t₁ t₂, h => False.elim (Nat.not_succ_le_zero _ h)
        | .mul t₁ t₂, h => False.elim (Nat.not_succ_le_zero _ h)
      refine Function.Injective.countable (f := f) fun ⟨t₁, h₁⟩ ⟨t₂, h₂⟩ heq => ?_
      cases t₁ <;> cases t₂ <;> simp [f, termDepth] at h₁ h₂ heq ⊢ <;> subst_vars <;> rfl
  | d + 1 => by
      have ih : Countable {t : RingTerm k // termDepth t ≤ d} := countable_ringTerm_depth d
      let T := {t : RingTerm k // termDepth t ≤ d}
      let f : {t : RingTerm k // termDepth t ≤ d + 1} → T ⊕ T ⊕ (T × T) ⊕ (T × T) := fun ⟨t, ht⟩ =>
        match t, ht with
        | .const a, _ => Sum.inl ⟨.const a, Nat.zero_le d⟩
        | .witness n, _ => Sum.inl ⟨.witness n, Nat.zero_le d⟩
        | .zero, _ => Sum.inl ⟨.zero, Nat.zero_le d⟩
        | .one, _ => Sum.inl ⟨.one, Nat.zero_le d⟩
        | .neg t, h => Sum.inr (Sum.inl ⟨t, Nat.le_of_succ_le_succ h⟩)
        | .add t₁ t₂, h =>
            Sum.inr (Sum.inr (Sum.inl
              (⟨t₁, le_trans (le_max_left _ _) (Nat.le_of_succ_le_succ h)⟩,
               ⟨t₂, le_trans (le_max_right _ _) (Nat.le_of_succ_le_succ h)⟩)))
        | .mul t₁ t₂, h =>
            Sum.inr (Sum.inr (Sum.inr
              (⟨t₁, le_trans (le_max_left _ _) (Nat.le_of_succ_le_succ h)⟩,
               ⟨t₂, le_trans (le_max_right _ _) (Nat.le_of_succ_le_succ h)⟩)))
      let g : T ⊕ T ⊕ (T × T) ⊕ (T × T) → RingTerm k
        | Sum.inl x => x.1
        | Sum.inr (Sum.inl x) => .neg x.1
        | Sum.inr (Sum.inr (Sum.inl (x, y))) => .add x.1 y.1
        | Sum.inr (Sum.inr (Sum.inr (x, y))) => .mul x.1 y.1
      have hgf : ∀ x : {t : RingTerm k // termDepth t ≤ d + 1}, g (f x) = x.1 := by
        rintro ⟨t, ht⟩; cases t <;> rfl
      refine Function.Injective.countable (f := f) fun x₁ x₂ heq => ?_
      exact Subtype.ext (by rw [← hgf x₁, ← hgf x₂, heq])

lemma countable_ringTerm {k : Type} [Countable k] : Countable (RingTerm k) := by
  have h : ∀ d : ℕ, Countable {t : RingTerm k // termDepth t ≤ d} := countable_ringTerm_depth
  refine Function.Injective.countable
    (f := fun t : RingTerm k =>
      (⟨termDepth t, ⟨t, le_rfl⟩⟩ : Σ d : ℕ, {t : RingTerm k // termDepth t ≤ d}))
    fun t₁ t₂ heq => ?_
  exact congr_arg (fun x : Σ d : ℕ, {t : RingTerm k // termDepth t ≤ d} => x.2.1) heq

noncomputable def termToMv {k : Type} [CommRing k] : RingTerm k → MvPolynomial ℕ k
  | .const a => MvPolynomial.C a
  | .witness n => MvPolynomial.X n
  | .zero => 0
  | .one => 1
  | .add t₁ t₂ => termToMv t₁ + termToMv t₂
  | .neg t => -(termToMv t)
  | .mul t₁ t₂ => termToMv t₁ * termToMv t₂

lemma aeval_termToMv {k R : Type} [CommRing k] [CommRing R] [Algebra k R]
    (α : ℕ → R) : ∀ t : RingTerm k, MvPolynomial.aeval α (termToMv t) = t.eval α
  | .const a => by simp [termToMv, RingTerm.eval]
  | .witness n => by simp [termToMv, RingTerm.eval]
  | .zero => by simp [termToMv, RingTerm.eval]
  | .one => by simp [termToMv, RingTerm.eval]
  | .add t₁ t₂ => by simp [termToMv, RingTerm.eval, aeval_termToMv α t₁, aeval_termToMv α t₂]
  | .neg t => by simp [termToMv, RingTerm.eval, aeval_termToMv α t]
  | .mul t₁ t₂ => by simp [termToMv, RingTerm.eval, aeval_termToMv α t₁, aeval_termToMv α t₂]

lemma termToMv_surjective {k : Type} [CommRing k] :
    Function.Surjective (termToMv (k := k)) := by
  intro P
  induction P using MvPolynomial.induction_on with
  | C a => exact ⟨.const a, rfl⟩
  | add p q hp hq =>
      obtain ⟨t₁, rfl⟩ := hp; obtain ⟨t₂, rfl⟩ := hq
      exact ⟨.add t₁ t₂, rfl⟩
  | mul_X p n hp =>
      obtain ⟨t, rfl⟩ := hp
      exact ⟨.mul t (.witness n), rfl⟩

lemma compiledStructureOfDiagram {k : Type} [Field k] (D : Set (RingLit k))
    (hfin : ∀ S : Finset (RingLit k), (S : Set (RingLit k)) ⊆ D →
      ∃ (R : Type) (_ : CommRing R) (_ : Algebra k R) (α : ℕ → R),
        Nontrivial R ∧ ∀ φ ∈ S, φ.Holds α)
    (hdec : ∀ t₁ t₂ : RingTerm k, RingLit.eq t₁ t₂ ∈ D ∨ RingLit.ne t₁ t₂ ∈ D)
    (hwit : ∀ t : RingTerm k, ∃ n : ℕ, RingLit.eq t (.witness n) ∈ D) :
    ∃ (C : Type) (_ : CommRing C) (_ : Algebra k C) (_ : Nontrivial C) (α : ℕ → C),
      Function.Surjective α ∧ ∀ φ : RingLit k, φ ∈ D ↔ φ.Holds α := by
  classical
  let G : Set (MvPolynomial ℕ k) :=
    {P | ∃ t₁ t₂ : RingTerm k, RingLit.eq t₁ t₂ ∈ D ∧ P = termToMv t₁ - termToMv t₂}
  let I : Ideal (MvPolynomial ℕ k) := Ideal.span G
  let C : Type := MvPolynomial ℕ k ⧸ I
  let α : ℕ → C := fun n => Ideal.Quotient.mk I (MvPolynomial.X n)
  have heval_mk : ∀ t : RingTerm k, t.eval α = Ideal.Quotient.mk I (termToMv t) := by
    intro t
    rw [← aeval_termToMv α t]
    have hhom : MvPolynomial.aeval α = Ideal.Quotient.mkₐ k I := by
      apply MvPolynomial.algHom_ext
      intro n
      simp [α]; rfl
    rw [hhom]
    rfl
  have hI_sound : ∀ P ∈ I, ∃ S : Finset (RingLit k), (S : Set (RingLit k)) ⊆ D ∧
      ∀ (R : Type) [CommRing R] [Algebra k R] (β : ℕ → R),
        (∀ φ ∈ S, φ.Holds β) → MvPolynomial.aeval β P = 0 := by
    intro P hP
    induction hP using Submodule.span_induction with
    | mem Q hQ =>
      rcases hQ with ⟨t₁, t₂, hmem, rfl⟩
      refine ⟨{RingLit.eq t₁ t₂}, ?_, fun R _ _ β hβ => ?_⟩
      · intro φ hφ; simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hφ; exact hφ ▸ hmem
      · rw [map_sub, aeval_termToMv, aeval_termToMv, sub_eq_zero]
        exact hβ _ (Finset.mem_singleton_self _)
    | zero => exact ⟨∅, by simp, fun _ _ _ _ _ => map_zero _⟩
    | add Q₁ Q₂ _ _ ih₁ ih₂ =>
      obtain ⟨S₁, hD₁, h₁⟩ := ih₁
      obtain ⟨S₂, hD₂, h₂⟩ := ih₂
      refine ⟨S₁ ∪ S₂, ?_, fun R _ _ β hβ => ?_⟩
      · rw [Finset.coe_union]; exact Set.union_subset hD₁ hD₂
      · rw [map_add, h₁ R β (fun φ hφ => hβ φ (Finset.mem_union_left _ hφ)),
          h₂ R β (fun φ hφ => hβ φ (Finset.mem_union_right _ hφ)), add_zero]
    | smul A Q _ ih =>
      obtain ⟨S, hD, h⟩ := ih
      exact ⟨S, hD, fun R _ _ β hβ => by rw [smul_eq_mul, map_mul, h R β hβ, mul_zero]⟩
  have hC_nontriv : Nontrivial C := by
    refine ⟨⟨1, 0, fun h10 => ?_⟩⟩
    have h1I : (1 : MvPolynomial ℕ k) ∈ I := by
      have : Ideal.Quotient.mk I (1 : MvPolynomial ℕ k) = 0 := h10
      exact Ideal.Quotient.eq_zero_iff_mem.mp this
    obtain ⟨S, hSD, hS⟩ := hI_sound 1 h1I
    obtain ⟨R, hCR, hAlg, β, hRnt, hβ⟩ := hfin S hSD
    have h10R := hS R β hβ
    rw [map_one] at h10R
    exact one_ne_zero h10R
  have hsurj : Function.Surjective α := by
    intro c
    obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective c
    obtain ⟨t, rfl⟩ := termToMv_surjective (k := k) P
    obtain ⟨n, hn⟩ := hwit t
    refine ⟨n, ?_⟩
    have hmem : termToMv t - termToMv (.witness n) ∈ I :=
      Ideal.subset_span ⟨t, .witness n, hn, rfl⟩
    exact (Ideal.Quotient.eq.mpr hmem).symm
  have hdiag : ∀ φ : RingLit k, φ ∈ D ↔ φ.Holds α := by
    have heq_iff : ∀ t₁ t₂ : RingTerm k, RingLit.eq t₁ t₂ ∈ D ↔ t₁.eval α = t₂.eval α := by
      intro t₁ t₂
      constructor
      · intro hmem
        rw [heval_mk, heval_mk]
        exact Ideal.Quotient.eq.mpr (Ideal.subset_span ⟨t₁, t₂, hmem, rfl⟩)
      · intro heq
        rcases hdec t₁ t₂ with hmem | hne
        · exact hmem
        · exfalso
          rw [heval_mk, heval_mk] at heq
          have hmemI : termToMv t₁ - termToMv t₂ ∈ I := Ideal.Quotient.eq.mp heq
          obtain ⟨S, hSD, hS⟩ := hI_sound _ hmemI
          let S' : Finset (RingLit k) := insert (RingLit.ne t₁ t₂) S
          have hS'D : (S' : Set (RingLit k)) ⊆ D := by
            rw [Finset.coe_insert]
            exact Set.insert_subset hne hSD
          obtain ⟨R, hCR, hAlg, β, _, hβ⟩ := hfin S' hS'D
          have h0 := hS R β (fun φ hφ => hβ φ (Finset.mem_insert_of_mem hφ))
          rw [map_sub, aeval_termToMv, aeval_termToMv, sub_eq_zero] at h0
          exact hβ _ (Finset.mem_insert_self _ _) h0
    intro φ
    cases φ with
    | eq t₁ t₂ => exact heq_iff t₁ t₂
    | ne t₁ t₂ =>
      change RingLit.ne t₁ t₂ ∈ D ↔ t₁.eval α ≠ t₂.eval α
      constructor
      · intro hne heq
        have hmem := (heq_iff t₁ t₂).mpr heq
        let S : Finset (RingLit k) := {RingLit.eq t₁ t₂, RingLit.ne t₁ t₂}
        have hSD : (S : Set (RingLit k)) ⊆ D := by
          intro ψ hψ
          simp only [S, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
            Set.mem_singleton_iff] at hψ
          rcases hψ with rfl | rfl <;> assumption
        obtain ⟨R, hCR, hAlg, β, _, hβ⟩ := hfin S hSD
        have h1 : t₁.eval β = t₂.eval β := hβ (RingLit.eq t₁ t₂) (by simp [S])
        have h2 : t₁.eval β ≠ t₂.eval β := hβ (RingLit.ne t₁ t₂) (by simp [S])
        exact h2 h1
      · intro hne
        rcases hdec t₁ t₂ with hmem | hmem
        · exact absurd ((heq_iff t₁ t₂).mp hmem) hne
        · exact hmem
  exact ⟨C, inferInstance, inferInstance, hC_nontriv, α, hsurj, hdiag⟩

lemma algEquiv_truncPoly_of_local_structure {k C : Type} [Field k] [CommRing C] [Algebra k C]
    [Nontrivial C] {l : ℕ} (hl1 : 1 ≤ l) (hl3 : l ≤ 3) (hperf : l = 1 ∨ PerfectField k)
    (αC : ℕ → C) (hαC_surj : Function.Surjective αC)
    (hLocal :
      (l = 1 ∧ ∀ x : C, IsUnit x ∨ x = 0) ∨
      (2 ≤ l ∧ ∃ z : C, z ^ (l - 1) ≠ 0 ∧ z ^ l = 0 ∧
        ∀ x : C, IsUnit x ∨ x ∈ Ideal.span {z}))
    (hAlg : ∀ m : ℕ, ∃ f : Polynomial k, f ≠ 0 ∧ (Polynomial.aeval (αC m) f) ^ l = 0)
    (hRoot : ∀ L : List ℕ, 1 ≤ L.length →
      ∃ w : ℕ, ((monicListToTerm (k := k) L (.witness w)).eval αC) ^ l = 0) :
    Nonempty (C ≃ₐ[k] TruncPoly (AlgebraicClosure k) l) := by
  classical
  have hloc : IsLocalRing C := by
    rcases hLocal with ⟨_, hfield⟩ | ⟨_, z, _, hz_eq, hspan⟩
    · exact IsLocalRing.of_nonunits_add fun a b ha hb => by
        have ha0 : a = 0 := (hfield a).resolve_left ha
        have hb0 : b = 0 := (hfield b).resolve_left hb
        rw [ha0, hb0, add_zero]
        exact not_isUnit_zero
    · have hspan_nu : ∀ x ∈ Ideal.span {z}, x ∈ nonunits C := by
        intro x hx hu
        rw [Ideal.mem_span_singleton] at hx
        obtain ⟨r, rfl⟩ := hx
        have h0 : (z * r) ^ l = 0 := by rw [mul_pow, hz_eq, zero_mul]
        exact (hu.pow l).ne_zero h0
      exact IsLocalRing.of_nonunits_add fun a b ha hb => by
        have ha' : a ∈ Ideal.span {z} := (hspan a).resolve_left ha
        have hb' : b ∈ Ideal.span {z} := (hspan b).resolve_left hb
        exact hspan_nu (a + b) ((Ideal.span {z}).add_mem ha' hb')
  let m := IsLocalRing.maximalIdeal C
  have hloc_cases :
      (l = 1 ∧ m = ⊥) ∨
      (2 ≤ l ∧ ∃ z : C, z ^ (l - 1) ≠ 0 ∧ z ^ l = 0 ∧ m = Ideal.span {z}) := by
    rcases hLocal with ⟨rfl, hfield⟩ | ⟨hl2, z, hz_ne, hz_eq, hspan⟩
    · refine Or.inl ⟨rfl, ?_⟩
      rw [eq_bot_iff]
      intro x hx
      rw [IsLocalRing.mem_maximalIdeal] at hx
      exact (Submodule.mem_bot C).mpr ((hfield x).resolve_left hx)
    · have hspan_nu : ∀ x ∈ Ideal.span {z}, x ∈ nonunits C := by
        intro x hx hu
        rw [Ideal.mem_span_singleton] at hx
        obtain ⟨r, rfl⟩ := hx
        have h0 : (z * r) ^ l = 0 := by rw [mul_pow, hz_eq, zero_mul]
        exact (hu.pow l).ne_zero h0
      refine Or.inr ⟨hl2, z, hz_ne, hz_eq, ?_⟩
      ext x
      rw [IsLocalRing.mem_maximalIdeal]
      exact ⟨fun hx => (hspan x).resolve_left hx, hspan_nu x⟩
  have hmpow : m ^ l = ⊥ := by
    rcases hloc_cases with ⟨rfl, hm0⟩ | ⟨_, z, _, hz_eq, hmz⟩
    · rw [pow_one, hm0]
    · rw [hmz, Ideal.span_singleton_pow, hz_eq, Ideal.span_singleton_eq_bot.mpr rfl]
  let E : Type := C ⧸ m
  have hmMax : m.IsMaximal := IsLocalRing.maximalIdeal.isMaximal C
  let _ : Field E := Ideal.Quotient.field m
  let π : C →ₐ[k] E := Ideal.Quotient.mkₐ k m
  have hπ_surj : Function.Surjective π := Ideal.Quotient.mk_surjective
  have hAlgE : Algebra.IsAlgebraic k E := by
    refine ⟨fun y => ?_⟩
    obtain ⟨r, rfl⟩ := hπ_surj y
    obtain ⟨n, rfl⟩ := hαC_surj r
    obtain ⟨f, hf0, hfpow⟩ := hAlg n
    refine ⟨f, hf0, ?_⟩
    have hmap := congr_arg π hfpow
    rw [map_pow, map_zero, ← Polynomial.aeval_algHom_apply] at hmap
    exact eq_zero_of_pow_eq_zero hmap
  have hAlgClosedE : IsAlgClosed E := by
    refine IsAlgClosed.of_exists_root E fun P hmon hirr => ?_
    have hdeg_pos : 1 ≤ P.natDegree := by
      by_contra hlt
      have h0 : P.natDegree = 0 := by omega
      have hP1 : P = 1 := eq_one_of_monic_natDegree_zero hmon h0
      exact hirr.not_isUnit (hP1 ▸ isUnit_one)
    obtain ⟨L, hLlen, hLP⟩ := exists_monicListToPoly_eq (hπ_surj.comp hαC_surj) hmon
    obtain ⟨w, hw⟩ := hRoot L (by omega)
    refine ⟨π (αC w), ?_⟩
    have hmap := congr_arg π.toRingHom hw
    rw [map_pow, map_zero, eval_monicListToTerm] at hmap
    change ((monicListToPoly (π ∘ αC) L).eval (π (αC w))) ^ l = 0 at hmap
    rw [hLP] at hmap
    exact eq_zero_of_pow_eq_zero hmap
  have hAlgClE : IsAlgClosure k E := ⟨hAlgClosedE, hAlgE⟩
  let eE : AlgebraicClosure k ≃ₐ[k] E := (IsAlgClosure.equiv k E (AlgebraicClosure k)).symm
  obtain ⟨F, hFF, hAlgF, ι, hι_inj, hF_surj⟩ := exists_coeff_field hl1 hl3 hmpow hperf
  have hπi_bij : Function.Bijective (π.comp ι) := by
    refine ⟨(π.comp ι).toRingHom.injective, fun y => ?_⟩
    obtain ⟨r, rfl⟩ := hπ_surj y
    obtain ⟨a, hra⟩ := hF_surj r
    refine ⟨a, ?_⟩
    have h0 : π (r - ι a) = 0 := (Ideal.Quotient.eq_zero_iff_mem).mpr hra
    rw [map_sub, sub_eq_zero] at h0
    exact h0.symm
  let eFE : F ≃ₐ[k] E := AlgEquiv.ofBijective (π.comp ι) hπi_bij
  let ιbar : AlgebraicClosure k →ₐ[k] C := ι.comp (eFE.symm.toAlgHom.comp eE.toAlgHom)
  have hπ_ιbar : ∀ a : AlgebraicClosure k, π (ιbar a) = eE a := fun a => by
    change (π.comp ι) (eFE.symm (eE a)) = eE a
    exact eFE.apply_symm_apply (eE a)
  have hιbar_surj : ∀ r : C, ∃ a : AlgebraicClosure k, r - ιbar a ∈ m := fun r => by
    refine ⟨eE.symm (π r), ?_⟩
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    change π (r - ιbar (eE.symm (π r))) = 0
    rw [map_sub, hπ_ιbar, eE.apply_symm_apply, sub_self]
  rcases hloc_cases with ⟨rfl, hm0⟩ | ⟨hl2, z, hz_ne, hz_eq, hmz⟩
  · have hιbar_bij : Function.Bijective ιbar := by
      refine ⟨ιbar.toRingHom.injective, fun r => ?_⟩
      obtain ⟨a, ha⟩ := hιbar_surj r
      change r - ιbar a ∈ m at ha
      rw [hm0, Submodule.mem_bot, sub_eq_zero] at ha
      exact ⟨a, ha.symm⟩
    let eCA : C ≃ₐ[k] AlgebraicClosure k := (AlgEquiv.ofBijective ιbar hιbar_bij).symm
    exact ⟨eCA.trans (truncPolyOneAlgEquiv k (AlgebraicClosure k)).symm⟩
  · let Kbar := AlgebraicClosure k
    let Ψpoly : Polynomial Kbar →ₐ[k] C :=
      { toRingHom := Polynomial.eval₂RingHom ιbar.toRingHom z
        commutes' := fun a => by
          change Polynomial.eval₂ ιbar.toRingHom z (Polynomial.C (algebraMap k Kbar a)) =
            algebraMap k C a
          rw [eval₂_C]
          exact ιbar.commutes a }
    have hker : ∀ P ∈ Ideal.span {(X : Polynomial Kbar) ^ l}, Ψpoly.toRingHom P = 0 := by
      intro P hP
      rw [Ideal.mem_span_singleton] at hP
      obtain ⟨Q, rfl⟩ := hP
      rw [map_mul]
      have hXl : Ψpoly.toRingHom ((X : Polynomial Kbar) ^ l) = 0 := by
        change Polynomial.eval₂ ιbar.toRingHom z (X ^ l) = 0
        rw [eval₂_X_pow, hz_eq]
      rw [hXl, zero_mul]
    let Ψ : TruncPoly Kbar l →ₐ[k] C :=
      { toRingHom := Ideal.Quotient.lift (Ideal.span {(X : Polynomial Kbar) ^ l})
          Ψpoly.toRingHom hker
        commutes' := fun a => by
          change Ideal.Quotient.lift _ Ψpoly.toRingHom hker
            (Ideal.Quotient.mk _ (Polynomial.C (algebraMap k Kbar a))) = algebraMap k C a
          rw [Ideal.Quotient.lift_mk]
          exact Ψpoly.commutes a }
    have hΨ_mk : ∀ P : Polynomial Kbar,
        Ψ (Ideal.Quotient.mk _ P) = Polynomial.eval₂ ιbar.toRingHom z P :=
      fun _ => rfl
    have hΨ_surj : Function.Surjective Ψ := by
      have hstep : ∀ d : ℕ, ∀ r : C, ∃ (P : Polynomial Kbar) (s : C),
          r = Polynomial.eval₂ ιbar.toRingHom z P + s * z ^ d := by
        intro d
        induction d with
        | zero => intro r; exact ⟨0, r, by simp⟩
        | succ d ih =>
          intro r
          obtain ⟨P, s, hr⟩ := ih r
          obtain ⟨a, hsa⟩ := hιbar_surj s
          change s - ιbar a ∈ m at hsa
          rw [hmz, Ideal.mem_span_singleton] at hsa
          obtain ⟨s', hs'⟩ := hsa
          refine ⟨P + Polynomial.C a * X ^ d, s', ?_⟩
          rw [eval₂_add, eval₂_mul, eval₂_C, eval₂_X_pow, pow_succ']
          linear_combination hr + z ^ d * hs'
      intro r
      obtain ⟨P, s, hr⟩ := hstep l r
      rw [hz_eq, mul_zero, add_zero] at hr
      exact ⟨Ideal.Quotient.mk _ P, hr.symm⟩
    have hΨ_inj : Function.Injective Ψ := by
      intro x y hxy
      have h0 : Ψ (x - y) = 0 := by rw [map_sub, hxy, sub_self]
      suffices hxy0 : x - y = 0 from sub_eq_zero.mp hxy0
      set w := x - y
      have hw_repr : w = truncMk (fun i => truncCoeff w i) :=
        ((truncPolyLinearEquiv Kbar l).left_inv w).symm
      have hsum0 : ∑ i : Fin l, ιbar (truncCoeff w i) * z ^ i.val = 0 := by
        rw [hw_repr, truncMk, hΨ_mk] at h0
        change (Polynomial.eval₂RingHom ιbar.toRingHom z) _ = 0 at h0
        rw [map_sum] at h0
        simpa [eval₂_mul, eval₂_C, eval₂_X_pow] using h0
      have hcoeff0 : ∀ j : ℕ, ∀ hj : j < l, truncCoeff w ⟨j, hj⟩ = 0 := by
        intro j
        induction j using Nat.strong_induction_on with
        | h j ih =>
          intro hj
          by_contra hne
          have hmul0 := congr_arg (· * z ^ (l - 1 - j)) hsum0
          rw [zero_mul, Finset.sum_mul] at hmul0
          rw [Finset.sum_eq_single ⟨j, hj⟩] at hmul0
          · have hexp : j + (l - 1 - j) = l - 1 := by omega
            rw [mul_assoc, ← pow_add, hexp] at hmul0
            apply hz_ne
            calc z ^ (l - 1) = 1 * z ^ (l - 1) := (one_mul _).symm
              _ = (ιbar (truncCoeff w ⟨j, hj⟩)⁻¹ * ιbar (truncCoeff w ⟨j, hj⟩)) * z ^ (l - 1) := by
                  rw [← map_mul, inv_mul_cancel₀ hne, map_one]
              _ = ιbar (truncCoeff w ⟨j, hj⟩)⁻¹ * (ιbar (truncCoeff w ⟨j, hj⟩) * z ^ (l - 1)) :=
                  mul_assoc _ _ _
              _ = 0 := by rw [hmul0, mul_zero]
          · intro i _ hij
            by_cases hlt : i.val < j
            · rw [ih i.val hlt i.isLt, map_zero, zero_mul, zero_mul]
            · have hgt : j < i.val := lt_of_le_of_ne (Nat.le_of_not_lt hlt)
                (fun h => hij (Fin.ext h.symm))
              have hge : l ≤ i.val + (l - 1 - j) := by omega
              rw [mul_assoc, ← pow_add,
                show i.val + (l - 1 - j) = l + (i.val + (l - 1 - j) - l) by omega,
                pow_add, hz_eq, zero_mul, mul_zero]
          · intro h; exact absurd (Finset.mem_univ _) h
      apply (truncPolyLinearEquiv Kbar l).injective
      ext i
      change truncCoeff w i = 0
      exact hcoeff0 i.val i.isLt
    exact ⟨(AlgEquiv.ofBijective Ψ ⟨hΨ_inj, hΨ_surj⟩).symm⟩

lemma enforceable_truncPoly_algClosure {k : Type} [Field k] [Countable k]
    {l : ℕ} (hl1 : 1 ≤ l) (hl3 : l ≤ 3) (hperf : l = 1 ∨ PerfectField k) :
    IsEnforceableModel k l (TruncPoly (AlgebraicClosure k) l) := by
  classical
  let Kbar := AlgebraicClosure k
  let M := TruncPoly Kbar l
  have hM_in : InArtKL k l M := truncPoly_inArtKL k Kbar l hl1
  have hCountTerm : Countable (RingTerm k) := countable_ringTerm
  have hNE_term : Nonempty (RingTerm k) := ⟨.zero⟩
  have hex_pair : ∃ f : ℕ → RingTerm k × RingTerm k, Function.Surjective f :=
    exists_surjective_nat (RingTerm k × RingTerm k)
  let pairEnum : ℕ → RingTerm k × RingTerm k := hex_pair.choose
  have hpair_surj : Function.Surjective pairEnum := hex_pair.choose_spec
  have hex_term : ∃ f : ℕ → RingTerm k, Function.Surjective f :=
    exists_surjective_nat (RingTerm k)
  let termEnum : ℕ → RingTerm k := hex_term.choose
  have hterm_surj : Function.Surjective termEnum := hex_term.choose_spec
  have hex_list : ∃ f : ℕ → List ℕ, Function.Surjective f :=
    exists_surjective_nat (List ℕ)
  let listEnum : ℕ → List ℕ := hex_list.choose
  have hlist_surj : Function.Surjective listEnum := hex_list.choose_spec
  let σ : List (Set (RingLit k)) → Set (RingLit k) := fun hist =>
    let p := hist.getLastD ∅
    if hp : IsCondition k l p then
      let β : ℕ → M := (realize_in_algClosure_truncPoly hl1 hl3 hperf hp).choose
      let Nf := freshBound p hp.1
      let N₀ := if h0 : IsCondition k l (hist.headD ∅) then freshBound (hist.headD ∅) h0.1 else 0
      let stepIdx := hist.length / 2
      if stepIdx = 0 then
        if l = 1 then p
        else p ∪ {.ne (termPow (.witness Nf) (l - 1)) .zero,
                  .eq (termPow (.witness Nf) l) .zero}
      else
        let q := (stepIdx - 1) / 4
        let r := (stepIdx - 1) % 4
        if r = 0 then
          let pair := pairEnum q
          if pair.1.eval β = pair.2.eval β then p ∪ {.eq pair.1 pair.2}
          else p ∪ {.ne pair.1 pair.2}
        else if r = 1 then
          let t := termEnum q
          let w := max Nf ((termVars t).sup id + 1)
          p ∪ {.eq t (.witness w)}
        else if r = 2 then
          let a₀ : Kbar := truncCoeff (β q) ⟨0, hl1⟩
          let f : Polynomial k := minpoly k a₀
          let algLit : RingLit k := .eq (termPow (polyToTerm f (.witness q)) l) .zero
          if a₀ ≠ 0 then
            let w := max Nf (q + 1)
            p ∪ {algLit, .eq (.mul (.witness q) (.witness w)) .one}
          else if hl1' : l = 1 then
            p ∪ {algLit, .eq (.witness q) .zero}
          else if truncCoeff (β N₀) ⟨0, hl1⟩ = 0 ∧ truncCoeff (β N₀) ⟨1, by omega⟩ ≠ 0 then
            let w := max (max Nf (q + 1)) (N₀ + 1)
            p ∪ {algLit, .eq (.witness q) (.mul (.witness w) (.witness N₀))}
          else
            p ∪ {algLit}
        else
          let L := listEnum q
          if L.length = 0 then p
          else
            let w := max Nf (L.foldr max 0 + 1)
            p ∪ {.eq (termPow (monicListToTerm L (.witness w)) l) .zero}
    else p
  have hσ_legal : IsLegalStrategy k l σ := by
    intro hist hpref _
    have hp_mem : hist.getLastD ∅ ∈ hist := getLastD_mem_of_ne_nil hpref.1 ∅
    have hp : IsCondition k l (hist.getLastD ∅) := hpref.2.1 _ hp_mem
    have hsub_p : ∀ q ∈ hist, q ⊆ hist.getLastD ∅ :=
      mem_subset_getLastD hpref.1 hpref.2.2 ∅
    have hcond_ext : ∀ (E : Set (RingLit k)), E.Finite →
        (∃ γ : ℕ → M, (∀ ψ ∈ hist.getLastD ∅, ψ.Holds γ) ∧ ∀ ψ ∈ E, ψ.Holds γ) →
        IsCondition k l (hist.getLastD ∅ ∪ E) ∧ ∀ q ∈ hist, q ⊆ hist.getLastD ∅ ∪ E := by
      intro E hEfin ⟨γ, hpγ, hEγ⟩
      refine ⟨⟨hp.1.union hEfin, M, inferInstance, inferInstance, γ, hM_in, ?_⟩,
        fun q hq => (hsub_p q hq).trans Set.subset_union_left⟩
      intro ψ hψ
      rcases hψ with hψ | hψ
      · exact hpγ ψ hψ
      · exact hEγ ψ hψ
    dsimp only [σ]
    rw [dif_pos hp]
    set p := hist.getLastD ∅
    set β : ℕ → M := (realize_in_algClosure_truncPoly hl1 hl3 hperf hp).choose
    have hβ : ∀ ψ ∈ p, ψ.Holds β :=
      (realize_in_algClosure_truncPoly hl1 hl3 hperf hp).choose_spec
    set Nf := freshBound p hp.1
    set N₀ := if h0 : IsCondition k l (hist.headD ∅) then freshBound (hist.headD ∅) h0.1 else 0
    set stepIdx := hist.length / 2
    by_cases h0 : stepIdx = 0
    · rw [if_pos h0]
      by_cases hl1' : l = 1
      · rw [if_pos hl1']; exact ⟨hp, hsub_p⟩
      · rw [if_neg hl1']
        let xbar : M := Ideal.Quotient.mk _ (X : Polynomial Kbar)
        let γ : ℕ → M := fun i => if i = Nf then xbar else β i
        refine hcond_ext _ (Set.toFinite _) ⟨γ, ?_, ?_⟩
        · intro ψ hψ
          refine (holds_congr ψ fun i hi => ?_).mpr (hβ ψ hψ)
          have := lt_freshBound hp.1 hψ hi
          simp [γ, show i ≠ Nf by omega]
        · intro ψ hψ
          rcases hψ with rfl | rfl
          · simp only [RingLit.Holds, eval_termPow, RingTerm.eval, γ, ↓reduceIte, xbar]
            intro h0
            rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at h0
            have hle := natDegree_le_of_dvd h0 (pow_ne_zero _ X_ne_zero)
            rw [natDegree_X_pow, natDegree_X_pow] at hle
            omega
          · simp only [RingLit.Holds, eval_termPow, RingTerm.eval, γ, ↓reduceIte, xbar]
            rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
            exact Ideal.subset_span (Set.mem_singleton _)
    · rw [if_neg h0]
      set q := (stepIdx - 1) / 4
      set r := (stepIdx - 1) % 4
      by_cases hr0 : r = 0
      · rw [if_pos hr0]
        set pair := pairEnum q
        by_cases heq : pair.1.eval β = pair.2.eval β
        · rw [if_pos heq]
          exact hcond_ext _ (Set.finite_singleton _) ⟨β, hβ, fun ψ hψ => hψ ▸ heq⟩
        · rw [if_neg heq]
          exact hcond_ext _ (Set.finite_singleton _) ⟨β, hβ, fun ψ hψ => hψ ▸ heq⟩
      · rw [if_neg hr0]
        by_cases hr1 : r = 1
        · rw [if_pos hr1]
          set t := termEnum q
          set w := max Nf ((termVars t).sup id + 1)
          let γ : ℕ → M := fun i => if i = w then t.eval β else β i
          refine hcond_ext _ (Set.finite_singleton _) ⟨γ, ?_, ?_⟩
          · intro ψ hψ
            refine (holds_congr ψ fun i hi => ?_).mpr (hβ ψ hψ)
            have := lt_freshBound hp.1 hψ hi
            simp [γ, show i ≠ w by omega]
          · intro ψ hψ
            rw [Set.mem_singleton_iff] at hψ; subst hψ
            simp only [RingLit.Holds, RingTerm.eval, γ, ↓reduceIte]
            refine eval_congr t fun i hi => ?_
            have hle : i ≤ (termVars t).sup id := Finset.le_sup (f := id) hi
            simp [show i ≠ w by omega]
        · rw [if_neg hr1]
          by_cases hr2 : r = 2
          · rw [if_pos hr2]
            set a₀ : Kbar := truncCoeff (β q) ⟨0, hl1⟩
            set f : Polynomial k := minpoly k a₀
            set algLit : RingLit k := .eq (termPow (polyToTerm f (.witness q)) l) .zero
            have halg_β : algLit.Holds β := by
              simp only [algLit, RingLit.Holds, eval_termPow, eval_polyToTerm, RingTerm.eval]
              refine truncPoly_pow_eq_zero_of_coeff_zero hl1 ?_
              change truncCoeffZeroAlgHom (k := k) hl1 (Polynomial.aeval (β q) f) = 0
              rw [← Polynomial.aeval_algHom_apply]
              exact minpoly.aeval k a₀
            by_cases ha0 : a₀ ≠ 0
            · rw [if_pos ha0]
              set w := max Nf (q + 1)
              have hu : IsUnit (β q) := (truncPoly_isUnit_iff hl1 (β q)).mpr ha0
              obtain ⟨u, hu'⟩ := hu
              let γ : ℕ → M := fun i => if i = w then ↑u⁻¹ else β i
              refine hcond_ext _ (Set.toFinite _) ⟨γ, ?_, ?_⟩
              · intro ψ hψ
                refine (holds_congr ψ fun i hi => ?_).mpr (hβ ψ hψ)
                have := lt_freshBound hp.1 hψ hi
                simp [γ, show i ≠ w by omega]
              · intro ψ hψ
                have hqw : q ≠ w := by omega
                rcases hψ with rfl | rfl
                · refine (holds_congr algLit fun i hi => ?_).mpr halg_β
                  have hvar : ∀ t : RingTerm k, ∀ n,
                      (∀ j ∈ termVars t, j = q) →
                      ∀ j ∈ termVars (termPow t n), j = q := by
                    intro t n ht
                    induction n with
                    | zero => intro j hj; simp [termPow, termVars] at hj
                    | succ n ih =>
                      intro j hj
                      simp only [termPow, termVars, Finset.mem_union] at hj
                      rcases hj with hj | hj
                      · exact ih j hj
                      · exact ht j hj
                  have hpoly_var : ∀ j ∈ termVars (polyToTerm f (.witness q)), j = q := by
                    intro j hj
                    have hsum_var : ∀ ts : List (RingTerm k),
                        (∀ t ∈ ts, ∀ m ∈ termVars t, m = q) →
                        ∀ m ∈ termVars (termSum ts), m = q := by
                      intro ts hts
                      induction ts with
                      | nil => intro m hm; simp [termSum, termVars] at hm
                      | cons t ts ih =>
                        intro m hm
                        simp only [termSum, termVars, Finset.mem_union] at hm
                        rcases hm with hm | hm
                        · exact hts t List.mem_cons_self m hm
                        · exact ih (fun t' ht' => hts t' (List.mem_cons_of_mem _ ht')) m hm
                    refine hsum_var _ ?_ j hj
                    intro t ht m hm
                    simp only [List.mem_map] at ht
                    obtain ⟨k', _, rfl⟩ := ht
                    simp only [termVars, Finset.empty_union] at hm
                    exact hvar (.witness q) k' (fun x hx => by simpa [termVars] using hx) m hm
                  simp only [algLit, litVars, termVars, Finset.union_empty] at hi
                  have hiq : i = q := hvar _ l hpoly_var i hi
                  subst hiq
                  simp [γ, hqw]
                · simp [RingLit.Holds, RingTerm.eval, γ, hqw, hu']
            · rw [if_neg ha0]
              have ha0' : a₀ = 0 := not_not.mp ha0
              by_cases hl1' : l = 1
              · rw [dif_pos hl1']
                refine hcond_ext _ (Set.toFinite _) ⟨β, hβ, ?_⟩
                intro ψ hψ
                rcases hψ with rfl | rfl
                · exact halg_β
                · simp only [RingLit.Holds, RingTerm.eval]
                  apply (truncPolyLinearEquiv Kbar l).injective
                  ext i
                  have hi : i = ⟨0, hl1⟩ := Fin.ext (by omega)
                  subst hi
                  change truncCoeff (β q) ⟨0, hl1⟩ = 0
                  exact ha0'
              · rw [dif_neg hl1']
                by_cases hN0 : truncCoeff (β N₀) ⟨0, hl1⟩ = 0 ∧
                    truncCoeff (β N₀) ⟨1, by omega⟩ ≠ 0
                · rw [if_pos hN0]
                  set w := max (max Nf (q + 1)) (N₀ + 1)
                  obtain ⟨u, hu⟩ := truncPoly_dvd_of_coeff_one_ne_zero (by omega)
                    hN0.1 hN0.2 ha0'
                  let γ : ℕ → M := fun i => if i = w then u else β i
                  refine hcond_ext _ (Set.toFinite _) ⟨γ, ?_, ?_⟩
                  · intro ψ hψ
                    refine (holds_congr ψ fun i hi => ?_).mpr (hβ ψ hψ)
                    have := lt_freshBound hp.1 hψ hi
                    simp [γ, show i ≠ w by omega]
                  · intro ψ hψ
                    have hqw : q ≠ w := by omega
                    have hN0w : N₀ ≠ w := by omega
                    rcases hψ with rfl | rfl
                    · simp only [algLit, RingLit.Holds, eval_termPow, eval_polyToTerm,
                        RingTerm.eval, γ, hqw, ↓reduceIte]
                      simpa [algLit, RingLit.Holds, eval_termPow, eval_polyToTerm,
                        RingTerm.eval] using halg_β
                    · simp [RingLit.Holds, RingTerm.eval, γ, hqw, hN0w, hu]
                · rw [if_neg hN0]
                  exact hcond_ext _ (Set.finite_singleton _) ⟨β, hβ, fun ψ hψ => hψ ▸ halg_β⟩
          · rw [if_neg hr2]
            set L := listEnum q
            by_cases hL0 : L.length = 0
            · rw [if_pos hL0]; exact ⟨hp, hsub_p⟩
            · rw [if_neg hL0]
              set w := max Nf (L.foldr max 0 + 1)
              let P : Polynomial Kbar :=
                monicListToPoly (fun n => truncCoeff (β n) ⟨0, hl1⟩) L
              have hPmd := monicListToPoly_monic_and_deg
                (fun n => truncCoeff (β n) ⟨0, hl1⟩) L
              have hPdeg : P.degree ≠ 0 := by
                rw [degree_eq_natDegree hPmd.1.ne_zero, hPmd.2]
                exact_mod_cast hL0
              obtain ⟨rK, hrK⟩ := IsAlgClosed.exists_root P hPdeg
              let γ : ℕ → M := fun i => if i = w then Ideal.Quotient.mk _ (C rK) else β i
              refine hcond_ext _ (Set.finite_singleton _) ⟨γ, ?_, ?_⟩
              · intro ψ hψ
                refine (holds_congr ψ fun i hi => ?_).mpr (hβ ψ hψ)
                have := lt_freshBound hp.1 hψ hi
                simp [γ, show i ≠ w by omega]
              · intro ψ hψ
                rw [Set.mem_singleton_iff] at hψ; subst hψ
                simp only [RingLit.Holds, eval_termPow]
                refine truncPoly_pow_eq_zero_of_coeff_zero hl1 ?_
                change (truncCoeffZeroAlgHom (k := k) hl1).toRingHom
                  ((monicListToTerm L (.witness w)).eval γ) = 0
                rw [eval_monicListToTerm (truncCoeffZeroAlgHom (k := k) hl1).toRingHom
                  γ (.witness w) L]
                have hγL : ∀ n ∈ L, (truncCoeffZeroAlgHom (k := k) hl1).toRingHom (γ n) =
                    truncCoeff (β n) ⟨0, hl1⟩ := by
                  intro n hn
                  have hlt := lt_foldr_max_succ L n hn
                  have hnw : n ≠ w := by omega
                  simp only [γ, hnw, ↓reduceIte]
                  rfl
                have hPeq : monicListToPoly
                    ((truncCoeffZeroAlgHom (k := k) hl1).toRingHom ∘ γ) L = P := by
                  ext j
                  simp only [P, monicListToPoly, coeff_add, coeff_X_pow, coeff_polyListToPoly]
                  by_cases hlt : j < L.length
                  · simp only [dif_pos hlt]
                    congr 1
                    exact hγL _ (List.getElem_mem hlt)
                  · simp only [dif_neg hlt]
                rw [hPeq]
                have hγw : (truncCoeffZeroAlgHom (k := k) hl1).toRingHom
                    ((RingTerm.witness w : RingTerm k).eval γ) = rK := by
                  simp only [RingTerm.eval, γ, ↓reduceIte]
                  change truncCoeff (Ideal.Quotient.mk _ (C rK)) ⟨0, hl1⟩ = rK
                  rw [truncCoeff_mk, coeff_C_zero]
                rw [hγw]
                exact hrK
  refine ⟨σ, hσ_legal, fun play hleg hfol => ?_⟩
  let D : Set (RingLit k) := ⋃ n, play n
  have hplay_mono : ∀ {a b : ℕ}, a ≤ b → play a ⊆ play b := by
    intro a b hab
    induction hab with
    | refl => exact Set.Subset.rfl
    | step _ ih => exact ih.trans (hleg.2 _)
  have hfin_D : ∀ S : Finset (RingLit k), (S : Set (RingLit k)) ⊆ D →
      ∃ (R : Type) (_ : CommRing R) (_ : Algebra k R) (α : ℕ → R),
        Nontrivial R ∧ ∀ φ ∈ S, φ.Holds α := by
    intro S hSD
    have hexN : ∃ N : ℕ, (S : Set (RingLit k)) ⊆ play N := by
      induction S using Finset.induction_on with
      | empty => exact ⟨0, by simp⟩
      | @insert φ T _ ih =>
        have hφD : φ ∈ D := hSD (by simp)
        obtain ⟨N₁, hN₁⟩ := Set.mem_iUnion.mp hφD
        obtain ⟨N₂, hN₂⟩ := ih (fun ψ hψ => hSD (by simp [hψ]))
        refine ⟨max N₁ N₂, fun ψ hψ => ?_⟩
        simp only [Finset.coe_insert, Set.mem_insert_iff] at hψ
        rcases hψ with rfl | hψ
        · exact hplay_mono (le_max_left _ _) hN₁
        · exact hplay_mono (le_max_right _ _) (hN₂ hψ)
    obtain ⟨N, hN⟩ := hexN
    obtain ⟨_, R, hCR, hAlg, α, hR, hα⟩ := hleg.1 N
    have hloc := hR.1
    exact ⟨R, hCR, hAlg, α, inferInstance, fun φ hφ => hα φ (hN hφ)⟩
  have hstep_eq : ∀ n : ℕ,
      let hist := List.ofFn (fun i : Fin (2 * n + 1) => play i.val)
      hist.length = 2 * n + 1 ∧ hist.getLastD ∅ = play (2 * n) ∧
        hist.headD ∅ = play 0 ∧ play (2 * n + 1) = σ hist := fun n => by
    refine ⟨List.length_ofFn, getLastD_ofFn play (2 * n) ∅, ?_, hfol n⟩
    rw [List.ofFn_succ, List.headD_cons]; rfl
  have hdec : ∀ t₁ t₂ : RingTerm k, RingLit.eq t₁ t₂ ∈ D ∨ RingLit.ne t₁ t₂ ∈ D := by
    intro t₁ t₂
    obtain ⟨q, hq⟩ := hpair_surj (t₁, t₂)
    let n := 4 * q + 1
    obtain ⟨hlen, hlast, _, hplay1⟩ := hstep_eq n
    have hp : IsCondition k l (play (2 * n)) := hleg.1 (2 * n)
    have hsub : play (2 * n + 1) ⊆ D := Set.subset_iUnion play (2 * n + 1)
    rw [hplay1] at hsub
    dsimp only [σ] at hsub
    rw [hlast, dif_pos hp, hlen] at hsub
    have hdiv : (2 * n + 1) / 2 = n := by omega
    rw [hdiv, if_neg (by omega : n ≠ 0)] at hsub
    have hq' : (n - 1) / 4 = q := by omega
    have hr' : (n - 1) % 4 = 0 := by omega
    rw [hq', hr', if_pos rfl, hq] at hsub
    split_ifs at hsub
    · exact Or.inl (hsub (Or.inr rfl))
    · exact Or.inr (hsub (Or.inr rfl))
  have hwit : ∀ t : RingTerm k, ∃ m : ℕ, RingLit.eq t (.witness m) ∈ D := by
    intro t
    obtain ⟨q, hq⟩ := hterm_surj t
    let n := 4 * q + 2
    obtain ⟨hlen, hlast, _, hplay1⟩ := hstep_eq n
    have hp : IsCondition k l (play (2 * n)) := hleg.1 (2 * n)
    have hsub : play (2 * n + 1) ⊆ D := Set.subset_iUnion play (2 * n + 1)
    rw [hplay1] at hsub
    dsimp only [σ] at hsub
    rw [hlast, dif_pos hp, hlen] at hsub
    have hdiv : (2 * n + 1) / 2 = n := by omega
    rw [hdiv, if_neg (by omega : n ≠ 0)] at hsub
    have hq' : (n - 1) / 4 = q := by omega
    have hr' : (n - 1) % 4 = 1 := by omega
    rw [hq', hr', if_neg (by norm_num), if_pos rfl, hq] at hsub
    exact ⟨_, hsub (Or.inr rfl)⟩
  obtain ⟨C, hCC, hAlgC, hNontrivC, αC, hαC_surj, hαC_diag⟩ :=
    compiledStructureOfDiagram D hfin_D hdec hwit
  let N₀ := freshBound (play 0) (hleg.1 0).1
  have hz_step0 : 2 ≤ l →
      (αC N₀) ^ (l - 1) ≠ 0 ∧ (αC N₀) ^ l = 0 ∧
      RingLit.ne (termPow (.witness N₀) (l - 1)) .zero ∈ play 1 ∧
      RingLit.eq (termPow (.witness N₀) l) .zero ∈ play 1 := by
    intro hl2
    obtain ⟨hlen, hlast, _, hplay1⟩ := hstep_eq 0
    have hp0 : IsCondition k l (play 0) := hleg.1 0
    have heq1 : play 1 = play 0 ∪
        {.ne (termPow (.witness N₀) (l - 1)) .zero,
         .eq (termPow (.witness N₀) l) .zero} := by
      rw [hplay1]
      dsimp only [σ]
      rw [hlast, dif_pos hp0, hlen]
      simp [N₀, show l ≠ 1 by omega]
    have hm1 : RingLit.ne (termPow (.witness N₀) (l - 1)) .zero ∈ play 1 := by
      rw [heq1]; exact Or.inr (Or.inl rfl)
    have hm2 : RingLit.eq (termPow (.witness N₀) l) .zero ∈ play 1 := by
      rw [heq1]; exact Or.inr (Or.inr rfl)
    have h1 := (hαC_diag _).mp (Set.mem_iUnion.mpr ⟨1, hm1⟩)
    have h2 := (hαC_diag _).mp (Set.mem_iUnion.mpr ⟨1, hm2⟩)
    simp only [RingLit.Holds, eval_termPow, RingTerm.eval] at h1 h2
    exact ⟨h1, h2, hm1, hm2⟩
  have hstep3 : ∀ q : ℕ,
      (∃ f : Polynomial k, f ≠ 0 ∧ (Polynomial.aeval (αC q) f) ^ l = 0) ∧
      (IsUnit (αC q) ∨
        (l = 1 ∧ αC q = 0) ∨
        (2 ≤ l ∧ αC q ∈ Ideal.span {αC N₀})) := by
    intro q
    let n := 4 * q + 3
    obtain ⟨hlen, hlast, hhead, hplay1⟩ := hstep_eq n
    have hp : IsCondition k l (play (2 * n)) := hleg.1 (2 * n)
    have hp0 : IsCondition k l (play 0) := hleg.1 0
    have hsub : play (2 * n + 1) ⊆ D := Set.subset_iUnion play (2 * n + 1)
    rw [hplay1] at hsub
    dsimp only [σ] at hsub
    rw [hlast, dif_pos hp, hhead, dif_pos hp0, hlen] at hsub
    have hdiv : (2 * n + 1) / 2 = n := by omega
    rw [hdiv, if_neg (by omega : n ≠ 0)] at hsub
    have hq' : (n - 1) / 4 = q := by omega
    have hr' : (n - 1) % 4 = 2 := by omega
    rw [hq', hr', if_neg (by norm_num), if_neg (by norm_num), if_pos rfl] at hsub
    set β : ℕ → M := (realize_in_algClosure_truncPoly hl1 hl3 hperf hp).choose
    have hβ : ∀ ψ ∈ play (2 * n), ψ.Holds β :=
      (realize_in_algClosure_truncPoly hl1 hl3 hperf hp).choose_spec
    set a₀ : Kbar := truncCoeff (β q) ⟨0, hl1⟩
    set f : Polynomial k := minpoly k a₀
    have hf_ne : f ≠ 0 :=
      (minpoly.monic (Algebra.IsAlgebraic.isAlgebraic a₀).isIntegral).ne_zero
    have halg_from : RingLit.eq (termPow (polyToTerm f (.witness q)) l) .zero ∈ D →
        ∃ f' : Polynomial k, f' ≠ 0 ∧ (Polynomial.aeval (αC q) f') ^ l = 0 := fun hmem => by
      have hh := (hαC_diag _).mp hmem
      simp only [RingLit.Holds, eval_termPow, eval_polyToTerm, RingTerm.eval] at hh
      exact ⟨f, hf_ne, hh⟩
    by_cases ha0 : a₀ ≠ 0
    · rw [if_pos ha0] at hsub
      refine ⟨halg_from (hsub (Or.inr (Or.inl rfl))), Or.inl ?_⟩
      have hu := (hαC_diag _).mp (hsub (Or.inr (Or.inr rfl)))
      simp only [RingLit.Holds, RingTerm.eval] at hu
      exact isUnit_of_mul_eq_one_comm _ _ hu
    · rw [if_neg ha0] at hsub
      by_cases hl1' : l = 1
      · rw [dif_pos hl1'] at hsub
        refine ⟨halg_from (hsub (Or.inr (Or.inl rfl))), Or.inr (Or.inl ⟨hl1', ?_⟩)⟩
        have hz := (hαC_diag _).mp (hsub (Or.inr (Or.inr rfl)))
        simpa [RingLit.Holds, RingTerm.eval] using hz
      · rw [dif_neg hl1'] at hsub
        have hl2 : 2 ≤ l := by omega
        obtain ⟨_, _, hm1, hm2⟩ := hz_step0 hl2
        have h1β := hβ _ (hplay_mono (by omega : 1 ≤ 2 * n) hm1)
        have h2β := hβ _ (hplay_mono (by omega : 1 ≤ 2 * n) hm2)
        simp only [RingLit.Holds, eval_termPow, RingTerm.eval] at h1β h2β
        have hN0_good := truncPoly_coeff_zero_one_of_nilp hl2 hl3 h1β h2β
        rw [if_pos hN0_good] at hsub
        refine ⟨halg_from (hsub (Or.inr (Or.inl rfl))), Or.inr (Or.inr ⟨hl2, ?_⟩)⟩
        have hdvd := (hαC_diag _).mp (hsub (Or.inr (Or.inr rfl)))
        simp only [RingLit.Holds, RingTerm.eval] at hdvd
        rw [Ideal.mem_span_singleton, hdvd, mul_comm]
        exact ⟨_, rfl⟩
  have hLocal :
      (l = 1 ∧ ∀ x : C, IsUnit x ∨ x = 0) ∨
      (2 ≤ l ∧ ∃ z : C, z ^ (l - 1) ≠ 0 ∧ z ^ l = 0 ∧
        ∀ x : C, IsUnit x ∨ x ∈ Ideal.span {z}) := by
    by_cases hl1' : l = 1
    · refine Or.inl ⟨hl1', fun x => ?_⟩
      obtain ⟨q, rfl⟩ := hαC_surj x
      rcases (hstep3 q).2 with hu | ⟨_, h0⟩ | ⟨hl2, _⟩
      · exact Or.inl hu
      · exact Or.inr h0
      · omega
    · have hl2 : 2 ≤ l := by omega
      obtain ⟨hne, heq, _, _⟩ := hz_step0 hl2
      refine Or.inr ⟨hl2, αC N₀, hne, heq, fun x => ?_⟩
      obtain ⟨q, rfl⟩ := hαC_surj x
      rcases (hstep3 q).2 with hu | ⟨h1, _⟩ | ⟨_, hsp⟩
      · exact Or.inl hu
      · omega
      · exact Or.inr hsp
  have hRoot : ∀ L : List ℕ, 1 ≤ L.length →
      ∃ w : ℕ, ((monicListToTerm (k := k) L (.witness w)).eval αC) ^ l = 0 := by
    intro L hL
    obtain ⟨q, hq⟩ := hlist_surj L
    let n := 4 * q + 4
    obtain ⟨hlen, hlast, _, hplay1⟩ := hstep_eq n
    have hp : IsCondition k l (play (2 * n)) := hleg.1 (2 * n)
    have hsub : play (2 * n + 1) ⊆ D := Set.subset_iUnion play (2 * n + 1)
    rw [hplay1] at hsub
    dsimp only [σ] at hsub
    rw [hlast, dif_pos hp, hlen] at hsub
    have hdiv : (2 * n + 1) / 2 = n := by omega
    rw [hdiv, if_neg (by omega : n ≠ 0)] at hsub
    have hq' : (n - 1) / 4 = q := by omega
    have hr' : (n - 1) % 4 = 3 := by omega
    rw [hq', hr', if_neg (by norm_num), if_neg (by norm_num), if_neg (by norm_num), hq,
      if_neg (by omega : L.length ≠ 0)] at hsub
    have hmem := (hαC_diag _).mp (hsub (Or.inr rfl))
    simp only [RingLit.Holds, eval_termPow] at hmem
    exact ⟨_, hmem⟩
  obtain ⟨e⟩ := algEquiv_truncPoly_of_local_structure hl1 hl3 hperf αC hαC_surj hLocal
    (fun m => (hstep3 m).1) hRoot
  exact compilesTo_of_algEquiv ⟨αC, hαC_surj, hαC_diag⟩ e

theorem main_proved :
    ∀ (k : Type) [Field k] [Countable k] (l : ℕ), 1 ≤ l →
      ∀ (M : Type) [CommRing M] [Algebra k M],
        IsEnforceableModel k l M ↔
          (l = 1 ∧ Nonempty (M ≃ₐ[k] AlgebraicClosure k)) ∨
          (PerfectField k ∧ (l = 2 ∨ l = 3) ∧
            Nonempty (M ≃ₐ[k] TruncPoly (AlgebraicClosure k) l)) := by
  intro k _ _ l hl M _ _
  constructor
  · intro hM
    by_cases hl4 : 4 ≤ l
    · exact False.elim (not_enforceable_of_four_le hl4 hM)
    · have hl3 : l ≤ 3 := by omega
      by_cases hl1 : l = 1
      · subst hl1
        have hT : IsEnforceableModel k 1 (TruncPoly (AlgebraicClosure k) 1) :=
          enforceable_truncPoly_algClosure le_rfl (by norm_num) (Or.inl rfl)
        have hA : IsEnforceableModel k 1 (AlgebraicClosure k) :=
          enforceable_of_algEquiv hT (truncPolyOneAlgEquiv k (AlgebraicClosure k))
        exact Or.inl ⟨rfl, enforceable_unique le_rfl hM hA⟩
      · have hl23 : l = 2 ∨ l = 3 := by omega
        by_cases hperf : PerfectField k
        · have hT : IsEnforceableModel k l (TruncPoly (AlgebraicClosure k) l) :=
            enforceable_truncPoly_algClosure hl hl3 (Or.inr hperf)
          exact Or.inr ⟨hperf, hl23, enforceable_unique hl hM hT⟩
        · exact False.elim (not_enforceable_of_not_perfect hperf hl23 hM)
  · rintro (⟨rfl, ⟨e⟩⟩ | ⟨hperf, hl23, ⟨e⟩⟩)
    · have hT : IsEnforceableModel k 1 (TruncPoly (AlgebraicClosure k) 1) :=
        enforceable_truncPoly_algClosure le_rfl (by norm_num) (Or.inl rfl)
      have hA : IsEnforceableModel k 1 (AlgebraicClosure k) :=
        enforceable_of_algEquiv hT (truncPolyOneAlgEquiv k (AlgebraicClosure k))
      exact enforceable_of_algEquiv hA e.symm
    · have hl3 : l ≤ 3 := by rcases hl23 with rfl | rfl <;> norm_num
      have hT : IsEnforceableModel k l (TruncPoly (AlgebraicClosure k) l) :=
        enforceable_truncPoly_algClosure hl hl3 (Or.inr hperf)
      exact enforceable_of_algEquiv hT e.symm

end Mo124149Proof

theorem OMA.solution : type_of% @OMA.S_mo_124149.main :=
  Mo124149Proof.main_proved
