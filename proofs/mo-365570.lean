import OMAStatements.S_mo_365570
import Mathlib
-- Credit: @pankajarm

open scoped BigOperators

namespace OMA.S_mo_365570

theorem shiftAt_comp {l : Nat} (alpha : Fin l → Nat) (τ : Equiv.Perm (Fin l)) (i : Fin l) (r : Nat) :
    shiftAt (fun k => alpha (τ k)) i r = fun k => shiftAt alpha (τ i) r (τ k) := by
  funext k
  simp only [shiftAt, τ.injective.eq_iff]

theorem vander_comp {l : Nat} (alpha : Fin l → Nat) (τ : Equiv.Perm (Fin l)) :
    vandermondeCoeff (fun i => alpha (τ i)) = (Equiv.Perm.sign τ : Int) * vandermondeCoeff alpha := by
  unfold vandermondeCoeff
  rw [Finset.mul_sum]
  rw [← Equiv.sum_comp (Equiv.mulRight τ)]
  apply Finset.sum_congr rfl
  intro σ _
  simp only [Equiv.coe_mulRight, Equiv.Perm.coe_mul, Function.comp_apply, Equiv.Perm.sign_mul]
  have : (∀ i, alpha (τ i) = staircase l (σ (τ i))) ↔ (∀ i, alpha i = staircase l (σ i)) := by
    constructor
    · intro h i; have := h (τ.symm i); simpa using this
    · intro h i; exact h (τ i)
  rw [if_congr this rfl rfl]
  split_ifs
  · push_cast; ring
  · simp

theorem frob_comp {l : Nat} (mu : List Nat) : ∀ (alpha : Fin l → Nat) (τ : Equiv.Perm (Fin l)),
    frobCoeff (fun i => alpha (τ i)) mu = (Equiv.Perm.sign τ : Int) * frobCoeff alpha mu := by
  induction mu with
  | nil => intro alpha τ; exact vander_comp alpha τ
  | cons r rs ih =>
    intro alpha τ
    simp only [frobCoeff]
    rw [Finset.mul_sum]
    rw [← Equiv.sum_comp τ (fun i => (Equiv.Perm.sign τ : Int) *
      if r ≤ alpha i then frobCoeff (shiftAt alpha i r) rs else 0)]
    apply Finset.sum_congr rfl
    intro i _
    rw [shiftAt_comp, ih]
    split_ifs <;> simp

theorem frob_zero_of_eq {l : Nat} (alpha : Fin l → Nat) (mu : List Nat) (i j : Fin l) (hij : i ≠ j)
    (h : alpha i = alpha j) : frobCoeff alpha mu = 0 := by
  have e := frob_comp mu alpha (Equiv.swap i j)
  have e2 : (fun k => alpha (Equiv.swap i j k)) = alpha := by
    funext k
    rcases eq_or_ne k i with rfl | hk
    · simp [h]
    rcases eq_or_ne k j with rfl | hk'
    · simp [h]
    · rw [Equiv.swap_apply_of_ne_of_ne hk hk']
  rw [e2, Equiv.Perm.sign_swap hij] at e
  simp at e
  linarith

theorem ite_sum_irrel {ι : Type} [Fintype ι] (c : Prop) [Decidable c] (g : ι → Int) :
    (if c then ∑ j, g j else 0) = ∑ j, if c then g j else 0 := by
  split_ifs <;> simp

theorem frob_swap {l : Nat} (x y : Nat) (rs : List Nat) (alpha : Fin l → Nat) :
    frobCoeff alpha (y :: x :: rs) = frobCoeff alpha (x :: y :: rs) := by
  simp only [frobCoeff, ite_sum_irrel]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro j _
  apply Finset.sum_congr rfl; intro i _
  rcases eq_or_ne i j with rfl | hij
  · have e1 : shiftAt (shiftAt alpha i y) i x = shiftAt (shiftAt alpha i x) i y := by
      funext k; unfold shiftAt; by_cases hk : k = i <;> simp [hk]; omega
    have a1 : shiftAt alpha i y i = alpha i - y := by simp [shiftAt]
    have a2 : shiftAt alpha i x i = alpha i - x := by simp [shiftAt]
    rw [a1, a2, e1]
    split_ifs <;> first | rfl | omega
  · have e1 : shiftAt (shiftAt alpha i y) j x = shiftAt (shiftAt alpha j x) i y := by
      funext k; simp only [shiftAt]
      by_cases hk : k = j
      · subst hk; simp [hij.symm, hij]
      · by_cases hk' : k = i
        · subst hk'; simp [hij, hk]
        · simp [hk, hk']
    have a1 : shiftAt alpha i y j = alpha j := by simp [shiftAt, hij.symm]
    have a2 : shiftAt alpha j x i = alpha i := by simp [shiftAt, hij]
    rw [a1, a2, e1]
    by_cases h1 : y ≤ alpha i <;> by_cases h2 : x ≤ alpha j <;> simp [h1, h2]

theorem frob_perm {l : Nat} {mu₁ mu₂ : List Nat} (h : List.Perm mu₁ mu₂) :
    ∀ alpha : Fin l → Nat, frobCoeff alpha mu₁ = frobCoeff alpha mu₂ := by
  induction h with
  | nil => intro; rfl
  | cons x _ ih => intro alpha; simp only [frobCoeff, ih]
  | swap x y rs => intro alpha; exact frob_swap x y rs alpha
  | trans _ _ ih1 ih2 => intro alpha; rw [ih1, ih2]

theorem sum_shiftAt {l : Nat} (alpha : Fin l → Nat) (i : Fin l) (r : Nat) (h : r ≤ alpha i) :
    (∑ k, shiftAt alpha i r k) + r = ∑ k, alpha k := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase _ alpha (Finset.mem_univ i)]
  rw [Finset.sum_congr rfl (fun k hk => (show shiftAt alpha i r k = alpha k by
    simp [shiftAt, Finset.ne_of_mem_erase hk]))]
  simp only [shiftAt, if_true]
  rw [show (∑ x ∈ Finset.univ.erase i, alpha x) = (Finset.univ.erase i).sum alpha from rfl]
  omega

theorem frob_degree {l : Nat} (mu : List Nat) : ∀ alpha : Fin l → Nat,
    (∑ i : Fin l, alpha i) ≠ (∑ i : Fin l, staircase l i) + mu.sum → frobCoeff alpha mu = 0 := by
  induction mu with
  | nil =>
    intro alpha h
    simp only [frobCoeff, vandermondeCoeff]
    apply Finset.sum_eq_zero
    intro σ _
    rw [if_neg]
    intro hσ
    apply h
    simp only [List.sum_nil, add_zero]
    rw [Finset.sum_congr rfl (fun i _ => hσ i)]
    exact Equiv.sum_comp σ (fun i => staircase l i)
  | cons r rs ih =>
    intro alpha h
    simp only [frobCoeff]
    apply Finset.sum_eq_zero
    intro i _
    split_ifs with hr
    · apply ih
      have := sum_shiftAt alpha i r hr
      simp only [List.sum_cons] at h
      omega
    · rfl

theorem vander_beta {l : Nat} (lam : Fin l → Nat) :
    vandermondeCoeff (betaSeq lam) = if ∀ i, lam i = 0 then 1 else 0 := by
  unfold vandermondeCoeff
  rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin l))]
  · simp only [Equiv.Perm.coe_one, id_eq, Equiv.Perm.sign_one, Units.val_one]
    have : (∀ i, betaSeq lam i = staircase l i) ↔ (∀ i, lam i = 0) := by
      simp only [betaSeq]; constructor
      · intro h i; have := h i; omega
      · intro h i; rw [h i, zero_add]
    rw [if_congr this rfl rfl]
  · intro σ _ hσ
    rw [if_neg]
    intro h
    apply hσ
    have hle : ∀ i, (σ i).val ≤ i.val := by
      intro i; have := h i; simp only [betaSeq, staircase] at this
      have h1 := (σ i).isLt; have h2 := i.isLt; omega
    have hsum : ∑ i, (σ i).val = ∑ i : Fin l, i.val := Equiv.sum_comp σ (fun i => i.val)
    have := (Finset.sum_eq_sum_iff_of_le (fun i _ => hle i)).mp hsum
    ext i
    simpa using this i (Finset.mem_univ i)
  · intro h; exact absurd (Finset.mem_univ _) h

theorem beta_anti {l : Nat} {lam : Fin l → Nat} (hl : IsPartition lam) {a b : Fin l} (h : a < b) :
    betaSeq lam b < betaSeq lam a := by
  have := hl a b h.le
  simp only [betaSeq, staircase]
  have h1 := b.isLt; have h2 : a.val < b.val := h
  omega

theorem gap_of_anti {l : Nat} (f : Fin l → Nat) (hf : ∀ a b : Fin l, a < b → f b < f a) :
    ∀ (d : Nat) (a b : Fin l), b.val = a.val + d → f b + d ≤ f a := by
  intro d
  induction d with
  | zero => intro a b h; rw [show b = a from Fin.ext (by omega)]; simp
  | succ d ih =>
    intro a b h
    have hc : a.val + d < l := by have := b.isLt; omega
    have h1 := ih a ⟨a.val + d, hc⟩ rfl
    have h2 := hf ⟨a.val + d, hc⟩ b (by show a.val + d < b.val; omega)
    omega

theorem partition_of_anti {l : Nat} (lam : Fin l → Nat)
    (hf : ∀ a b : Fin l, a < b → betaSeq lam b < betaSeq lam a) : IsPartition lam := by
  intro a b hab
  have := gap_of_anti _ hf (b.val - a.val) a b (by have : a.val ≤ b.val := hab; omega)
  simp only [betaSeq, staircase] at this
  have h1 := b.isLt; have : a.val ≤ b.val := hab
  omega

theorem hook_unique {l : Nat} {lam : Fin l → Nat} {r : Nat} {i j j' : Fin l}
    (h : isRimHook lam r i j) (h' : isRimHook lam r i j') : j = j' := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have a := h.2.2.2 j' hlt
    have b := h'.2.2.1 j' (lt_of_le_of_lt h.1 hlt) le_rfl
    omega
  · have a := h'.2.2.2 j hlt
    have b := h.2.2.1 j (lt_of_le_of_lt h'.1 hlt) le_rfl
    omega

theorem no_hook {l : Nat} {lam : Fin l → Nat} (hl : IsPartition lam) {r : Nat} {i k : Fin l}
    (hk : k ≠ i) (hv : betaSeq lam k = betaSeq lam i - r) (j : Fin l) : ¬ isRimHook lam r i j := by
  intro h
  rcases lt_or_gt_of_ne hk with hlt | hlt
  · have := beta_anti hl hlt; omega
  · by_cases hkj : k ≤ j
    · have := h.2.2.1 k hlt hkj; omega
    · have := h.2.2.2 k (lt_of_not_ge hkj); omega

theorem exists_hook {l : Nat} {lam : Fin l → Nat} (hl : IsPartition lam) {r : Nat} {i : Fin l}
    (hr : r ≤ betaSeq lam i) (hz : ∀ k, k ≠ i → betaSeq lam k ≠ betaSeq lam i - r) :
    ∃ j, isRimHook lam r i j := by
  classical
  let S := Finset.univ.filter (fun k : Fin l => i ≤ k ∧ (k = i ∨ betaSeq lam i - r < betaSeq lam k))
  have hiS : i ∈ S := by simp [S]
  let j := S.max' ⟨i, hiS⟩
  have hjS : j ∈ S := S.max'_mem _
  have hmax : ∀ k ∈ S, k ≤ j := fun k hk => S.le_max' k hk
  simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hjS
  refine ⟨j, hjS.1, hr, ?_, ?_⟩
  · intro k hik hkj
    rcases hjS.2 with hji | hlt
    · exact absurd (lt_of_lt_of_le hik hkj) (by rw [hji]; exact lt_irrefl _)
    · rcases eq_or_lt_of_le hkj with rfl | hkj'
      · exact hlt
      · have := beta_anti hl hkj'; omega
  · intro k hjk
    by_contra hge
    have hne := hz k (by intro h; subst h; exact absurd (lt_of_le_of_lt hjS.1 hjk) (lt_irrefl _))
    have hk : k ∈ S := by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨le_of_lt (lt_of_le_of_lt hjS.1 hjk), Or.inr (by omega)⟩
    exact absurd (hmax k hk) (not_le.mpr hjk)

theorem hook_ge_st {l : Nat} {lam : Fin l → Nat} (hl : IsPartition lam) {r : Nat} {i j : Fin l}
    (h : isRimHook lam r i j) : staircase l j ≤ betaSeq lam i - r := by
  by_cases hj : j.val + 1 < l
  · have := h.2.2.2 ⟨j.val + 1, hj⟩ (by show j.val < j.val + 1; omega)
    simp only [betaSeq, staircase] at this ⊢
    omega
  · simp only [staircase]; omega

theorem beta_remove {l : Nat} {lam : Fin l → Nat} (hl : IsPartition lam) {r : Nat} {i j : Fin l}
    (h : isRimHook lam r i j) (k : Fin l) :
    betaSeq (removeRimHook lam r i j) k = shiftAt (betaSeq lam) i r (Fin.cycleIcc i j k) := by
  have : NeZero l := NeZero.of_pos (Fin.pos i)
  have hst := hook_ge_st hl h
  have hij := h.1
  rcases lt_or_ge k i with hki | hik
  · rw [Fin.cycleIcc_of_lt hki]
    simp only [betaSeq, removeRimHook, shiftAt, if_neg (Fin.ne_of_lt hki)]
    rw [dif_neg (by intro hh; exact absurd hh.1 (not_le.mpr hki)),
      if_neg (by intro hh; subst hh; exact absurd hij (not_le.mpr hki))]
  rcases lt_or_ge k j with hkj | hjk
  · rw [Fin.cycleIcc_of_ge_of_lt hik hkj]
    have hkj' : k.val < j.val := hkj
    have hik' : i.val ≤ k.val := hik
    have hv : (k + 1 : Fin l).val = k.val + 1 := Fin.val_add_one_of_lt' (by have := j.isLt; omega)
    have e1 : (k + 1 : Fin l) = ⟨k.val + 1, by omega⟩ := Fin.ext hv
    have hne : (k + 1 : Fin l) ≠ i := by intro hh; rw [Fin.ext_iff, hv] at hh; omega
    simp only [shiftAt, if_neg hne]
    rw [e1]
    have hlj : 1 ≤ lam j := by
      have := h.2.2.1 j (lt_of_le_of_lt hik hkj) le_rfl
      simp only [betaSeq] at this hst ⊢
      omega
    have hp := hl ⟨k.val + 1, by omega⟩ j (by show k.val + 1 ≤ j.val; omega)
    simp only [betaSeq, removeRimHook, dif_pos (show i ≤ k ∧ k < j from ⟨hik, hkj⟩), staircase]
    have := j.isLt
    omega
  rcases eq_or_lt_of_le hjk with rfl | hjk'
  · rw [Fin.cycleIcc_of_last hij]
    simp only [shiftAt, if_true, betaSeq, removeRimHook]
    rw [dif_neg (by intro hh; exact absurd hh.2 (lt_irrefl _))]
    simp only [betaSeq] at hst
    omega
  · rw [Fin.cycleIcc_of_gt hjk']
    have hne : k ≠ i := by intro hh; subst hh; exact absurd (lt_of_le_of_lt hij hjk') (lt_irrefl _)
    simp only [shiftAt, if_neg hne, betaSeq, removeRimHook]
    rw [dif_neg (by intro hh; exact absurd (lt_trans hh.2 hjk') (lt_irrefl _)), if_neg (Fin.ne_of_gt hjk')]

theorem remove_cases {l : Nat} {lam : Fin l → Nat} (hl : IsPartition lam) {r : Nat} {i j : Fin l}
    (h : isRimHook lam r i j) (p : Fin l) :
    (∃ q : Fin l, betaSeq (removeRimHook lam r i j) p = betaSeq lam q ∧
      ((p.val < i.val ∧ q.val = p.val) ∨ (i.val ≤ p.val ∧ p.val < j.val ∧ q.val = p.val + 1) ∨
        (j.val < p.val ∧ q.val = p.val))) ∨
    (p = j ∧ betaSeq (removeRimHook lam r i j) p = betaSeq lam i - r) := by
  have : NeZero l := NeZero.of_pos (Fin.pos i)
  rw [beta_remove hl h p]
  have hij : i.val ≤ j.val := h.1
  rcases lt_or_ge p i with hpi | hip
  · left; refine ⟨p, ?_, Or.inl ⟨hpi, rfl⟩⟩
    rw [Fin.cycleIcc_of_lt hpi]; simp [shiftAt, Fin.ne_of_lt hpi]
  rcases lt_or_ge p j with hpj | hjp
  · left
    have hv : (p + 1 : Fin l).val = p.val + 1 := Fin.val_add_one_of_lt' (by
      have := j.isLt; have : p.val < j.val := hpj; omega)
    refine ⟨p + 1, ?_, Or.inr (Or.inl ⟨hip, hpj, hv⟩)⟩
    rw [Fin.cycleIcc_of_ge_of_lt hip hpj]
    have hne : (p + 1 : Fin l) ≠ i := by
      intro hh; rw [Fin.ext_iff, hv] at hh; have : i.val ≤ p.val := hip; omega
    simp [shiftAt, hne]
  rcases eq_or_lt_of_le hjp with rfl | hjp'
  · right; refine ⟨rfl, ?_⟩
    rw [Fin.cycleIcc_of_last h.1]; simp [shiftAt]
  · left; refine ⟨p, ?_, Or.inr (Or.inr ⟨hjp', rfl⟩)⟩
    rw [Fin.cycleIcc_of_gt hjp']
    have hne : p ≠ i := by
      intro hh; subst hh; have : j.val < p.val := hjp'; omega
    simp [shiftAt, hne]

theorem remove_partition {l : Nat} {lam : Fin l → Nat} (hl : IsPartition lam) {r : Nat} {i j : Fin l}
    (h : isRimHook lam r i j) : IsPartition (removeRimHook lam r i j) := by
  apply partition_of_anti
  intro a b hab
  have hab' : a.val < b.val := hab
  have hij : i.val ≤ j.val := h.1
  have hB : ∀ x y : Fin l, x.val < y.val → betaSeq lam y < betaSeq lam x :=
    fun x y hxy => beta_anti hl hxy
  have c3 : ∀ k : Fin l, i.val < k.val → k.val ≤ j.val → betaSeq lam i - r < betaSeq lam k :=
    fun k h1 h2 => h.2.2.1 k h1 h2
  have c4 : ∀ k : Fin l, j.val < k.val → betaSeq lam k < betaSeq lam i - r :=
    fun k h1 => h.2.2.2 k h1
  rcases remove_cases hl h a with ⟨qa, ha, hqa⟩ | ⟨rfl, ha⟩ <;>
    rcases remove_cases hl h b with ⟨qb, hb, hqb⟩ | ⟨rfl, hb⟩ <;> (try rw [ha, hb])
  · apply hB; omega
  · rcases hqa with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2⟩
    · have := hB qa i (by omega); omega
    · exact c3 qa (by omega) (by omega)
    · omega
  · rcases hqb with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2⟩
    · omega
    · omega
    · exact c4 qb (by omega)
  · omega

theorem step_i {l : Nat} {lam : Fin l → Nat} (hl : IsPartition lam) (r : Nat) (rs : List Nat)
    (IH : ∀ lam' : Fin l → Nat, IsPartition lam' → frobCoeff (betaSeq lam') rs = mnChar lam' rs)
    (i : Fin l) :
    (if r ≤ betaSeq lam i then frobCoeff (shiftAt (betaSeq lam) i r) rs else 0) =
      ∑ j : Fin l, if isRimHook lam r i j then
        ((-1 : Int) ^ (j.val - i.val)) * mnChar (removeRimHook lam r i j) rs else 0 := by
  by_cases hr : r ≤ betaSeq lam i
  · rw [if_pos hr]
    by_cases hz : ∃ k, k ≠ i ∧ betaSeq lam k = betaSeq lam i - r
    · obtain ⟨k, hk, hv⟩ := hz
      rw [frob_zero_of_eq _ rs i k (Ne.symm hk) (by simp [shiftAt, hk, hv])]
      symm
      apply Finset.sum_eq_zero
      intro j _
      rw [if_neg (no_hook hl hk hv j)]
    · push Not at hz
      obtain ⟨j, hj⟩ := exists_hook hl hr hz
      rw [Finset.sum_eq_single j (fun j' _ hj' => by
        rw [if_neg (fun hh => hj' (hook_unique hh hj))]) (fun h => absurd (Finset.mem_univ j) h)]
      rw [if_pos hj, ← IH _ (remove_partition hl hj)]
      have e : betaSeq (removeRimHook lam r i j) =
          fun k => shiftAt (betaSeq lam) i r (Fin.cycleIcc i j k) := funext (beta_remove hl hj)
      rw [e, frob_comp, Fin.sign_cycleIcc_of_le hj.1]
      push_cast
      rw [← mul_assoc, ← mul_pow]
      norm_num
  · rw [if_neg hr]
    symm
    apply Finset.sum_eq_zero
    intro j _
    rw [if_neg (fun hh => hr hh.2.1)]

theorem part3 {l : Nat} (mu : List Nat) : ∀ (lam : Fin l → Nat), IsPartition lam →
    frobCoeff (betaSeq lam) mu = mnChar lam mu := by
  induction mu with
  | nil => intro lam _; simp only [frobCoeff, mnChar, vander_beta]
  | cons r rs ih =>
    intro lam hl
    simp only [frobCoeff, mnChar]
    exact Finset.sum_congr rfl (fun i _ => step_i hl r rs ih i)

theorem mn_collapse {l : Nat} (lam : Fin l → Nat) (r : Nat) (rs : List Nat) (i0 j0 : Fin l)
    (h0 : isRimHook lam r i0 j0) (hi : ∀ i j, isRimHook lam r i j → i = i0) :
    mnChar lam (r :: rs) = (-1 : Int) ^ (j0.val - i0.val) * mnChar (removeRimHook lam r i0 j0) rs := by
  simp only [mnChar]
  rw [Finset.sum_eq_single i0]
  · rw [Finset.sum_eq_single j0]
    · rw [if_pos h0]
    · intro j _ hj; rw [if_neg (fun hh => hj (hook_unique hh h0))]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro i _ hi'
    apply Finset.sum_eq_zero
    intro j _
    rw [if_neg (fun hh => hi' (hi i j hh))]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem rowPart_partition (l n : Nat) : IsPartition (rowPart l n) := by
  intro a b hab
  simp only [rowPart]
  have : a.val ≤ b.val := hab
  split_ifs <;> omega

theorem colPart_partition (l n : Nat) : IsPartition (colPart l n) := by
  intro a b hab
  simp only [colPart]
  have : a.val ≤ b.val := hab
  split_ifs <;> omega

theorem part4 (l : Nat) (mu : List Nat) : ∀ n : Nat, 0 < l → (∀ r ∈ mu, 0 < r) → mu.sum = n →
    mnChar (rowPart l n) mu = 1 := by
  induction mu with
  | nil =>
    intro n _ _ hn
    simp only [List.sum_nil] at hn
    subst hn
    simp [mnChar, rowPart]
  | cons r rs ih =>
    intro n hl hpos hn
    simp only [List.sum_cons] at hn
    have hr : 0 < r := hpos r (by simp)
    let i0 : Fin l := ⟨0, hl⟩
    have hb : ∀ k : Fin l, betaSeq (rowPart l n) k = (if k.val = 0 then n else 0) + (l - 1 - k.val) := by
      intro k; rfl
    have h0 : isRimHook (rowPart l n) r i0 i0 := by
      refine ⟨le_rfl, ?_, ?_, ?_⟩
      · rw [hb]; simp [i0]; omega
      · intro k h1 h2; exact absurd (lt_of_lt_of_le h1 h2) (lt_irrefl _)
      · intro k hk
        have hk' : 0 < k.val := hk
        rw [hb, hb]; simp only [i0, if_true, if_neg (Nat.pos_iff_ne_zero.mp hk')]
        have := k.isLt; omega
    rw [mn_collapse _ r rs i0 i0 h0]
    · have e : removeRimHook (rowPart l n) r i0 i0 = rowPart l (n - r) := by
        funext k
        simp only [removeRimHook]
        rw [dif_neg (fun hh => absurd (lt_of_le_of_lt hh.1 hh.2) (lt_irrefl _))]
        by_cases hk : k = i0
        · rw [if_pos hk, hk, hb]; simp [i0, rowPart, staircase]; omega
        · rw [if_neg hk]
          have : k.val ≠ 0 := fun hh => hk (Fin.ext hh)
          simp [rowPart, this]
      rw [e, ih (n - r) hl (fun x hx => hpos x (by simp [hx])) (by omega)]
      simp
    · intro i j hh
      by_contra hi
      have hi' : i.val ≠ 0 := fun h => hi (Fin.ext h)
      have hr2 := hh.2.1
      rw [hb, if_neg hi'] at hr2
      have hlt : i.val + r < l := by omega
      apply no_hook (rowPart_partition l n) (k := ⟨i.val + r, hlt⟩) (fun h => by
        rw [Fin.ext_iff] at h; simp at h; omega) (by rw [hb, hb]; simp only [Fin.val_mk]; split_ifs <;> omega) j hh

theorem part5 (l : Nat) (mu : List Nat) : ∀ n : Nat, n ≤ l → (∀ r ∈ mu, 0 < r) → mu.sum = n →
    mnChar (colPart l n) mu = (mu.map (fun r => (-1 : Int) ^ (r - 1))).prod := by
  induction mu with
  | nil =>
    intro n _ _ hn
    simp only [List.sum_nil] at hn
    subst hn
    simp [mnChar, colPart]
  | cons r rs ih =>
    intro n hnl hpos hn
    simp only [List.sum_cons] at hn
    have hr : 0 < r := hpos r (by simp)
    have hb : ∀ k : Fin l, betaSeq (colPart l n) k = (if k.val < n then 1 else 0) + (l - 1 - k.val) := by
      intro k; rfl
    let i0 : Fin l := ⟨n - r, by omega⟩
    let j0 : Fin l := ⟨n - 1, by omega⟩
    have h0 : isRimHook (colPart l n) r i0 j0 := by
      refine ⟨show n - r ≤ n - 1 by omega, ?_, ?_, ?_⟩
      · rw [hb]; simp only [i0, Fin.val_mk]; split_ifs <;> omega
      · intro k h1 h2
        have h1' : n - r < k.val := h1
        have h2' : k.val ≤ n - 1 := h2
        have := k.isLt
        rw [hb, hb]; simp only [i0, Fin.val_mk]; split_ifs <;> omega
      · intro k hk
        have hk' : n - 1 < k.val := hk
        have := k.isLt
        rw [hb, hb]; simp only [i0, Fin.val_mk]; split_ifs <;> omega
    rw [mn_collapse _ r rs i0 j0 h0]
    · have e : removeRimHook (colPart l n) r i0 j0 = colPart l (n - r) := by
        funext k
        simp only [removeRimHook, colPart]
        by_cases hk1 : i0 ≤ k ∧ k < j0
        · rw [dif_pos hk1]
          have a1 : n - r ≤ k.val := hk1.1
          have a2 : k.val < n - 1 := hk1.2
          have := k.isLt
          split_ifs with q1 <;> first | omega | (simp only [Fin.val_mk] at q1; omega)
        · rw [dif_neg hk1]
          by_cases hk2 : k = j0
          · rw [if_pos hk2, hb]; subst hk2
            simp only [i0, j0, staircase, Fin.val_mk]
            split_ifs <;> omega
          · rw [if_neg hk2]
            have : k.val ≠ n - 1 := fun hh => hk2 (Fin.ext hh)
            have : ¬ (n - r ≤ k.val ∧ k.val < n - 1) := fun hh => hk1 hh
            split_ifs <;> omega
      rw [e, ih (n - r) (by omega) (fun x hx => hpos x (by simp [hx])) (by omega)]
      simp only [List.map_cons, List.prod_cons, j0, i0]
      congr 2
      omega
    · intro i j hh
      have hr2 := hh.2.1
      rw [hb] at hr2
      by_contra hi
      have hi' : i.val ≠ n - r := fun h => hi (Fin.ext h)
      by_cases hin : i.val < n
      · rw [if_pos hin] at hr2
        by_cases hlt : i.val + r < n
        · apply no_hook (colPart_partition l n) (k := ⟨i.val + r, by omega⟩) (fun h => by
            rw [Fin.ext_iff] at h; simp at h; omega)
            (by rw [hb, hb]; simp only [Fin.val_mk]; split_ifs <;> omega) j hh
        · apply no_hook (colPart_partition l n) (k := ⟨i.val + r - 1, by omega⟩) (fun h => by
            rw [Fin.ext_iff] at h; simp at h; omega)
            (by rw [hb, hb]; simp only [Fin.val_mk]; split_ifs <;> omega) j hh
      · rw [if_neg hin] at hr2
        apply no_hook (colPart_partition l n) (k := ⟨i.val + r, by omega⟩) (fun h => by
          rw [Fin.ext_iff] at h; simp at h; omega)
          (by rw [hb, hb]; simp only [Fin.val_mk]; split_ifs <;> omega) j hh

end OMA.S_mo_365570

theorem OMA.solution : type_of% @OMA.S_mo_365570.main := by
  refine ⟨fun alpha mu => ⟨fun τ => OMA.S_mo_365570.frob_comp mu alpha τ,
      fun i j hij h => OMA.S_mo_365570.frob_zero_of_eq alpha mu i j hij h⟩,
    fun alpha mu₁ mu₂ => ⟨fun h => OMA.S_mo_365570.frob_perm h alpha,
      fun h => OMA.S_mo_365570.frob_degree mu₁ alpha h⟩,
    fun lam mu hl => OMA.S_mo_365570.part3 mu lam hl,
    fun l n mu hl hpos hsum => OMA.S_mo_365570.part4 l mu n hl hpos hsum,
    fun l n mu hl hpos hsum => OMA.S_mo_365570.part5 l mu n hl hpos hsum⟩
