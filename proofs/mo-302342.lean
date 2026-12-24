import OMAStatements.S_mo_302342
import Mathlib
-- Credit: @pankajarm

open Filter
open scoped Topology

namespace OMA.X90W6

open OMA.S_mo_302342

theorem ent_upper {β : Type*} [Fintype β] (p : β → ℝ) (T : Finset β)
    (h0 : ∀ b, 0 ≤ p b) (h1 : ∑ b, p b = 1) (hT : ∀ b, b ∉ T → p b = 0) :
    ∑ b, Real.negMulLog (p b) ≤ Real.log T.card := by
  have hsum : ∑ b, Real.negMulLog (p b) = ∑ b ∈ T, Real.negMulLog (p b) := by
    rw [← Finset.sum_subset (Finset.subset_univ T)]
    intro b _ hb; rw [hT b hb, Real.negMulLog_zero]
  have h1' : ∑ b ∈ T, p b = 1 := by
    rw [← h1, ← Finset.sum_subset (Finset.subset_univ T)]
    intro b _ hb; exact hT b hb
  have hTne : T.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    rw [h] at h1'; simp at h1'
  have hc : (0 : ℝ) < T.card := by exact_mod_cast hTne.card_pos
  have J := Real.concaveOn_negMulLog.le_map_sum (t := T) (w := fun _ => 1 / (T.card : ℝ))
    (p := p) (fun _ _ => by positivity) (by simp; field_simp) (fun b _ => h0 b)
  simp only [smul_eq_mul] at J
  rw [← Finset.mul_sum, ← Finset.mul_sum, h1', mul_one] at J
  rw [hsum]
  have : Real.negMulLog (1 / (T.card : ℝ)) = (1 / T.card) * Real.log T.card := by
    simp [Real.negMulLog, Real.log_inv]
  rw [this] at J
  have := mul_le_mul_of_nonneg_left J hc.le
  field_simp at this
  linarith

theorem ent_lower {β : Type*} [Fintype β] (p : β → ℝ) (m : ℝ)
    (h0 : ∀ b, 0 ≤ p b) (h1 : ∑ b, p b = 1) (hm : ∀ b, p b ≤ (2 : ℝ) ^ (-m)) :
    m * Real.log 2 ≤ ∑ b, Real.negMulLog (p b) := by
  have key : ∀ b, p b * (m * Real.log 2) ≤ Real.negMulLog (p b) := by
    intro b
    rcases (h0 b).eq_or_lt with h | h
    · rw [← h]; simp
    · rw [Real.negMulLog]
      have : Real.log (p b) ≤ -m * Real.log 2 := by
        have := Real.log_le_log h (hm b)
        rwa [Real.log_rpow (by norm_num)] at this
      nlinarith
  calc m * Real.log 2 = ∑ b, p b * (m * Real.log 2) := by rw [← Finset.sum_mul, h1, one_mul]
    _ ≤ _ := Finset.sum_le_sum fun b _ => key b

theorem entropy_eq {n : ℕ} (select : (Fin n → Bool) → Finset (Fin n)) :
    entropy select = (∑ S, Real.negMulLog (probability select S)) / Real.log 2 := by
  rw [entropy, Finset.sum_div]
  congr 1; ext S
  rw [Real.negMulLog, Real.logb]; ring

theorem prob_nonneg {n : ℕ} (select : (Fin n → Bool) → Finset (Fin n)) (S) :
    0 ≤ probability select S := by
  unfold probability; positivity

theorem prob_sum {n : ℕ} (select : (Fin n → Bool) → Finset (Fin n)) :
    ∑ S, probability select S = 1 := by
  classical
  unfold probability
  rw [← Finset.sum_div]
  have h := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Fin n → Bool)))
    (t := Finset.univ) (f := select) (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _))
  have h2 : (Finset.univ : Finset (Fin n → Bool)).card = 2 ^ n := by simp
  rw [div_eq_one_iff_eq (by positivity)]
  have : ((∑ S, (Finset.univ.filter (fun w : Fin n → Bool => select w = S)).card : ℕ) : ℝ) = 2 ^ n := by
    rw [← h, h2]; push_cast; ring
  rw [← this]; push_cast
  rfl

theorem agree_card {n : ℕ} (W : Finset (Fin n → Bool)) (P : Finset (Fin n))
    (h : ∀ w ∈ W, ∀ w' ∈ W, ∀ p ∈ P, w p = w' p) : W.card ≤ 2 ^ (n - P.card) := by
  classical
  have := Finset.card_le_card_of_injOn (s := W) (t := (Finset.univ : Finset ({x // x ∈ Pᶜ} → Bool)))
    (fun w x => w x.1) (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _)) (by
      intro w hw w' hw' he
      funext x
      by_cases hx : x ∈ P
      · exact h w hw w' hw' x hx
      · exact congrFun he ⟨x, Finset.mem_compl.2 hx⟩)
  simpa [Finset.card_compl] using this

end OMA.X90W6

namespace OMA.X90W6

open OMA.S_mo_302342

theorem div_inj {L a b c d : ℕ} (hb : b < L) (hd : d < L) (h : a * L + b = c * L + d) :
    a = c ∧ b = d := by
  have hL : 0 < L := by omega
  have h1 : (b + a * L) / L = (d + c * L) / L := by rw [add_comm b, add_comm d, h]
  rw [Nat.add_mul_div_right _ _ hL, Nat.add_mul_div_right _ _ hL, Nat.div_eq_of_lt hb,
    Nat.div_eq_of_lt hd] at h1
  simp at h1
  subst h1
  exact ⟨rfl, by omega⟩

theorem bit_lt {n k t : ℕ} (hR : k * (t+1) ≤ n) (j : Fin k) (i : Fin (t+1)) :
    j.val * (t+1) + i.val < n := by
  have h1 := j.isLt; have h2 := i.isLt
  have : (j.val + 1) * (t+1) ≤ k * (t+1) := Nat.mul_le_mul_right _ h1
  nlinarith

theorem pos_lt {n k t : ℕ} (hL : k * 2^(t+1) ≤ n) (j : Fin k) (v : Fin (2^(t+1))) :
    j.val * 2^(t+1) + v.val < n := by
  have h1 := j.isLt; have h2 := v.isLt
  have : (j.val + 1) * 2^(t+1) ≤ k * 2^(t+1) := Nat.mul_le_mul_right _ h1
  nlinarith

def bitPos {n k t : ℕ} (hR : k * (t+1) ≤ n) (j : Fin k) (i : Fin (t+1)) : Fin n :=
  ⟨j.val * (t+1) + i.val, bit_lt hR j i⟩

def bitsVal {n k t : ℕ} (hR : k * (t+1) ≤ n) (w : Fin n → Bool) (j : Fin k) : Fin (2^(t+1)) :=
  finFunctionFinEquiv (fun i : Fin (t+1) => if w (bitPos hR j i) then (1 : Fin 2) else 0)

def encPos {n k t : ℕ} (hR : k * (t+1) ≤ n) (hL : k * 2^(t+1) ≤ n) (w : Fin n → Bool)
    (j : Fin k) : Fin n :=
  ⟨j.val * 2^(t+1) + (bitsVal hR w j).val, pos_lt hL j _⟩

noncomputable def enc {n k t : ℕ} (hR : k * (t+1) ≤ n) (hL : k * 2^(t+1) ≤ n)
    (w : Fin n → Bool) : Finset (Fin n) := by
  classical
  exact Finset.univ.image (encPos hR hL w)

theorem enc_card {n k t : ℕ} (hR : k * (t+1) ≤ n) (hL : k * 2^(t+1) ≤ n)
    (w : Fin n → Bool) : (enc hR hL w).card = k := by
  classical
  unfold enc
  rw [Finset.card_image_of_injective _ ?_]
  · simp
  intro j j' h
  have h' := congrArg Fin.val h
  simp only [encPos] at h'
  exact Fin.ext (div_inj (bitsVal hR w j).isLt (bitsVal hR w j').isLt h').1

theorem enc_agree {n k t : ℕ} (hR : k * (t+1) ≤ n) (hL : k * 2^(t+1) ≤ n)
    (w w' : Fin n → Bool) (h : enc hR hL w = enc hR hL w') (j : Fin k) (i : Fin (t+1)) :
    w (bitPos hR j i) = w' (bitPos hR j i) := by
  classical
  have hm : encPos hR hL w j ∈ enc hR hL w' := by
    rw [← h]; unfold enc; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  unfold enc at hm
  obtain ⟨j', _, hj'⟩ := Finset.mem_image.1 hm
  have h' := congrArg Fin.val hj'
  simp only [encPos] at h'
  obtain ⟨hjj, hv⟩ := div_inj (bitsVal hR w' j').isLt (bitsVal hR w j).isLt h'
  have hjj' : j' = j := Fin.ext hjj
  subst hjj'
  have hv' : bitsVal hR w' j' = bitsVal hR w j' := Fin.ext hv
  unfold bitsVal at hv'
  have := congrFun (finFunctionFinEquiv.injective hv') i
  cases h1 : w (bitPos hR j' i) <;> cases h2 : w' (bitPos hR j' i) <;> simp_all

noncomputable def PB {n k t : ℕ} (hR : k * (t+1) ≤ n) : Finset (Fin n) := by
  classical
  exact Finset.univ.image (fun ji : Fin k × Fin (t+1) => bitPos hR ji.1 ji.2)

theorem PB_card {n k t : ℕ} (hR : k * (t+1) ≤ n) : (PB hR).card = k * (t+1) := by
  classical
  unfold PB
  rw [Finset.card_image_of_injective _ ?_]
  · simp
  intro a b h
  have h' := congrArg Fin.val h
  simp only [bitPos] at h'
  obtain ⟨h1, h2⟩ := div_inj a.2.isLt b.2.isLt h'
  exact Prod.ext (Fin.ext h1) (Fin.ext h2)

end OMA.X90W6

namespace OMA.X90W6

open OMA.S_mo_302342

theorem posA_zero {n : ℕ} (i : Fin n) : cyclic i (0 + n - 1) = cyclic i (n - 1) := by
  simp

theorem posA_succ {n : ℕ} (i : Fin n) (j : ℕ) : cyclic i (j + 1 + n - 1) = cyclic i j := by
  have hn : 0 < n := Nat.zero_lt_of_lt i.isLt
  apply Fin.ext
  simp only [cyclic]
  have : i.val + (j + 1 + n - 1) = (i.val + j) + n := by omega
  rw [this, Nat.add_mod_right]

theorem posA_inj_aux {n t : ℕ} (w : Fin n → Bool) (htn : t < n) (i i' : Fin n)
    (hi : i ∈ starts w t) (hi' : i' ∈ starts w t) (j j' : ℕ) (hj : j ≤ t) (hjj : j' ≤ j)
    (h : cyclic i (j + n - 1) = cyclic i' (j' + n - 1)) : i = i' ∧ j = j' := by
  classical
  have hn : 0 < n := Nat.zero_lt_of_lt i.isLt
  have h' := congrArg Fin.val h
  simp only [cyclic] at h'
  set d := j - j' with hd
  have e1 : i.val + (j + n - 1) = (i.val + d) + (j' + n - 1) := by omega
  rw [e1, Nat.add_comm (i'.val)] at h'
  rw [Nat.add_comm (i.val + d)] at h'
  have h2 : (i.val + d) % n = i'.val % n := Nat.ModEq.add_left_cancel' _ h'
  rw [Nat.mod_eq_of_lt i'.isLt] at h2
  rcases Nat.eq_zero_or_pos d with hd0 | hd0
  · rw [hd0, Nat.add_zero, Nat.mod_eq_of_lt i.isLt] at h2
    exact ⟨Fin.ext h2, by omega⟩
  · exfalso
    simp only [starts, Finset.mem_filter] at hi hi'
    have hz := hi.2.2 (d - 1) (by omega)
    have heq : cyclic i' (n - 1) = cyclic i (d - 1) := by
      apply Fin.ext
      simp only [cyclic]
      rw [← h2]
      have : i.val + d + (n - 1) = (i.val + (d - 1)) + n := by omega
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, this, Nat.add_mod_right]
    rw [heq, hz] at hi'
    exact Bool.false_ne_true hi'.2.1

noncomputable def PA {n : ℕ} (t : ℕ) (S : Finset (Fin n)) : Finset (Fin n) := by
  classical
  exact (S ×ˢ Finset.range (t+1)).image (fun p => cyclic p.1 (p.2 + n - 1))

theorem PA_card {n t : ℕ} (w : Fin n → Bool) (htn : t < n) (S : Finset (Fin n))
    (hS : S ⊆ starts w t) : (PA t S).card = S.card * (t+1) := by
  classical
  unfold PA
  rw [Finset.card_image_of_injOn, Finset.card_product, Finset.card_range]
  rintro ⟨i, j⟩ hp ⟨i', j'⟩ hp' h
  simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.coe_range,
    Set.mem_Iio] at hp hp' h
  rcases le_total j' j with hjj | hjj
  · obtain ⟨a, b⟩ := posA_inj_aux w htn i i' (hS hp.1) (hS hp'.1) j j' (by omega) hjj h
    rw [a, b]
  · obtain ⟨a, b⟩ := posA_inj_aux w htn i' i (hS hp'.1) (hS hp.1) j' j (by omega) hjj h.symm
    rw [a, b]

theorem PA_agree {n t : ℕ} (S : Finset (Fin n)) (w w' : Fin n → Bool)
    (hw : S ⊆ starts w t) (hw' : S ⊆ starts w' t) :
    ∀ p ∈ PA t S, w p = w' p := by
  classical
  intro p hp
  unfold PA at hp
  obtain ⟨⟨i, j⟩, hij, rfl⟩ := Finset.mem_image.1 hp
  simp only [Finset.mem_product, Finset.mem_range] at hij
  have h1 := hw hij.1; have h2 := hw' hij.1
  simp only [starts, Finset.mem_filter] at h1 h2
  rcases j with _ | j
  · simp only [posA_zero, h1.2.1, h2.2.1]
  · simp only [posA_succ, h1.2.2 j (by omega), h2.2.2 j (by omega)]

end OMA.X90W6

namespace OMA.X90W6

open OMA.S_mo_302342

noncomputable def sel {n k t : ℕ} (hR : k * (t+1) ≤ n) (hL : k * 2^(t+1) ≤ n)
    (w : Fin n → Bool) : Finset (Fin n) := by
  classical
  exact if h : k ≤ (starts w t).card then (Finset.exists_subset_card_eq h).choose
    else enc hR hL w

theorem sel_card {n k t : ℕ} (hR : k * (t+1) ≤ n) (hL : k * 2^(t+1) ≤ n)
    (w : Fin n → Bool) : (sel hR hL w).card = k := by
  classical
  unfold sel
  split_ifs with h
  · exact (Finset.exists_subset_card_eq h).choose_spec.2
  · exact enc_card hR hL w

theorem sel_sub {n k t : ℕ} (hR : k * (t+1) ≤ n) (hL : k * 2^(t+1) ≤ n)
    (w : Fin n → Bool) (h : k ≤ (starts w t).card) : sel hR hL w ⊆ starts w t := by
  classical
  unfold sel
  rw [dif_pos h]
  exact (Finset.exists_subset_card_eq h).choose_spec.1

theorem sel_fiber {n k t : ℕ} (hR : k * (t+1) ≤ n) (hL : k * 2^(t+1) ≤ n) (htn : t < n)
    (S : Finset (Fin n)) :
    (Finset.univ.filter (fun w : Fin n → Bool => sel hR hL w = S)).card ≤
      2 * 2 ^ (n - k * (t+1)) := by
  classical
  set WA := Finset.univ.filter (fun w : Fin n → Bool => k ≤ (starts w t).card ∧ sel hR hL w = S)
  set WB := Finset.univ.filter (fun w : Fin n → Bool => enc hR hL w = S)
  have hsub : Finset.univ.filter (fun w : Fin n → Bool => sel hR hL w = S) ⊆ WA ∪ WB := by
    intro w hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
    by_cases h : k ≤ (starts w t).card
    · exact Finset.mem_union_left _ (by simp [WA, h, hw])
    · apply Finset.mem_union_right
      have : sel hR hL w = enc hR hL w := by unfold sel; rw [dif_neg h]
      simp [WB, ← this, hw]
  have hA : WA.card ≤ 2 ^ (n - k * (t+1)) := by
    rcases WA.eq_empty_or_nonempty with he | ⟨w0, hw0⟩
    · rw [he]; simp
    · simp only [WA, Finset.mem_filter, Finset.mem_univ, true_and] at hw0
      have hS0 : S ⊆ starts w0 t := hw0.2 ▸ sel_sub hR hL w0 hw0.1
      have hcard : (PA t S).card = k * (t+1) := by
        rw [PA_card w0 htn S hS0, ← hw0.2, sel_card]
      rw [← hcard]
      apply agree_card
      intro w hw w' hw'
      simp only [WA, Finset.mem_filter, Finset.mem_univ, true_and] at hw hw'
      exact PA_agree S w w' (hw.2 ▸ sel_sub hR hL w hw.1) (hw'.2 ▸ sel_sub hR hL w' hw'.1)
  have hB : WB.card ≤ 2 ^ (n - k * (t+1)) := by
    rw [← PB_card hR]
    apply agree_card
    intro w hw w' hw' p hp
    simp only [WB, Finset.mem_filter, Finset.mem_univ, true_and] at hw hw'
    unfold PB at hp
    obtain ⟨⟨j, i⟩, _, rfl⟩ := Finset.mem_image.1 hp
    exact enc_agree hR hL w w' (hw.trans hw'.symm) j i
  calc _ ≤ (WA ∪ WB).card := Finset.card_le_card hsub
    _ ≤ WA.card + WB.card := Finset.card_union_le _ _
    _ ≤ _ := by omega

theorem sel_entropy {n k t : ℕ} (hR : k * (t+1) ≤ n) (hL : k * 2^(t+1) ≤ n) (htn : t < n) :
    ((k * (t+1) : ℕ) : ℝ) - 1 ≤ entropy (sel hR hL) := by
  rw [entropy_eq, le_div_iff₀ (Real.log_pos (by norm_num))]
  apply ent_lower _ _ (prob_nonneg _) (prob_sum _)
  intro S
  unfold probability
  have hf := sel_fiber hR hL htn S
  have hf' : ((Finset.univ.filter (fun w : Fin n → Bool => sel hR hL w = S)).card : ℝ) ≤
      2 * 2 ^ (n - k * (t+1)) := by exact_mod_cast hf
  rw [div_le_iff₀ (by positivity)]
  refine hf'.trans (le_of_eq ?_)
  rw [← Real.rpow_natCast, ← Real.rpow_natCast, Nat.cast_sub hR]
  rw [← Real.rpow_add (by norm_num)]
  conv_lhs => rw [show (2:ℝ) * (2:ℝ) ^ ((n:ℝ) - ((k * (t+1) : ℕ) : ℝ)) =
    (2:ℝ) ^ ((1:ℝ) + ((n:ℝ) - ((k * (t+1) : ℕ) : ℝ))) by
      rw [Real.rpow_add (by norm_num), Real.rpow_one]]
  congr 1; ring

end OMA.X90W6

namespace OMA.X90W6

open OMA.S_mo_302342

theorem sixteen_le (l : ℕ) (hl : 8 ≤ l) : 16 * l ≤ 2 ^ l := by
  induction l, hl using Nat.le_induction with
  | base => norm_num
  | succ m hm ih => rw [pow_succ]; omega

theorem upper_part : ∀ (n k : ℕ) (select : (Fin n → Bool) → Finset (Fin n)),
    (∀ w, (select w).card = k) → entropy select ≤ Real.logb 2 (n.choose k : ℝ) := by
  classical
  intro n k select hk
  rw [entropy_eq, Real.logb]
  apply div_le_div_of_nonneg_right _ (Real.log_nonneg (by norm_num))
  have := ent_upper (probability select) (Finset.powersetCard k Finset.univ)
    (prob_nonneg _) (prob_sum _) (by
      intro S hS
      unfold probability
      have : Finset.univ.filter (fun w : Fin n → Bool => select w = S) = ∅ := by
        apply Finset.filter_false_of_mem
        intro w _ hw
        apply hS
        rw [Finset.mem_powersetCard]
        exact ⟨Finset.subset_univ _, hw ▸ hk w⟩
      rw [this]; simp)
  simpa [Finset.card_powersetCard] using this

theorem lower_part : ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      0 < count n ∧ ∃ select : (Fin n → Bool) → Finset (Fin n),
        (∀ w, (select w).card = count n) ∧
        (∀ w, count n ≤ (starts w (threshold n)).card →
          select w ⊆ starts w (threshold n)) ∧
        c * (count n : ℝ) * Real.logb 2 (Real.logb 2 (n : ℝ)) ≤ entropy select := by
  refine ⟨1/4, by norm_num, ?_⟩
  rw [Filter.eventually_atTop]
  refine ⟨256, fun n hn => ?_⟩
  have hn0 : n ≠ 0 := by omega
  set l := Nat.log 2 n with hl
  have hl8 : 8 ≤ l := Nat.le_log_of_pow_le (by norm_num) (by norm_num; omega)
  have hpl : 2 ^ l ≤ n := Nat.pow_log_le_self 2 hn0
  have hnl : n < 2 ^ (l+1) := Nat.lt_pow_succ_log_self (by norm_num) n
  have h16 := sixteen_le l hl8
  have hmax : max 1 l = l := by omega
  set t := threshold n with ht
  have ht' : t = Nat.log 2 l := rfl
  have htl : 2 ^ t ≤ l := by rw [ht']; exact Nat.pow_log_le_self 2 (by omega)
  have hlt : l < 2 ^ (t+1) := by rw [ht']; exact Nat.lt_pow_succ_log_self (by norm_num) l
  have httt : t < 2 ^ t := Nat.lt_two_pow_self
  set k := count n with hk
  have hk' : k = n / (8 * l) := by rw [hk, count, hmax]
  have hk8 : k * (8 * l) ≤ n := by rw [hk']; exact Nat.div_mul_le_self _ _
  have hk2 : 2 ≤ k := by
    rw [hk', Nat.le_div_iff_mul_le (by omega)]; omega
  have hL : k * 2 ^ (t+1) ≤ n := by
    have : 2 ^ (t+1) ≤ 8 * l := by rw [pow_succ]; omega
    exact (Nat.mul_le_mul_left k this).trans hk8
  have hR : k * (t+1) ≤ n := by
    have : t + 1 ≤ 8 * l := by omega
    exact (Nat.mul_le_mul_left k this).trans hk8
  have htn : t < n := by omega
  refine ⟨by omega, sel hR hL, sel_card hR hL, sel_sub hR hL, ?_⟩
  have hE := sel_entropy hR hL htn
  -- real estimates
  have hnR : (1:ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have hlog1 : 0 < Real.logb 2 (n:ℝ) := Real.logb_pos (by norm_num) hnR
  have hlog2 : Real.logb 2 (n:ℝ) < (l:ℝ) + 1 := by
    rw [Real.logb_lt_iff_lt_rpow (by norm_num) (by linarith)]
    have : ((2 ^ (l+1) : ℕ) : ℝ) = (2:ℝ) ^ ((l:ℝ) + 1) := by
      rw [show ((l:ℝ) + 1) = ((l + 1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]; push_cast; rfl
    rw [← this]; exact_mod_cast hnl
  have hlog3 : Real.logb 2 (Real.logb 2 (n:ℝ)) ≤ (t:ℝ) + 1 := by
    rw [Real.logb_le_iff_le_rpow (by norm_num) hlog1]
    have : ((2 ^ (t+1) : ℕ) : ℝ) = (2:ℝ) ^ ((t:ℝ) + 1) := by
      rw [show ((t:ℝ) + 1) = ((t + 1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]; push_cast; rfl
    rw [← this]
    have : ((l:ℝ) + 1) ≤ ((2 ^ (t+1) : ℕ) : ℝ) := by exact_mod_cast hlt
    linarith
  have hkR : (2:ℝ) ≤ k := by exact_mod_cast hk2
  have hcast : ((k * (t+1) : ℕ) : ℝ) = (k:ℝ) * ((t:ℝ) + 1) := by push_cast; ring
  rw [hcast] at hE
  have ht0 : (0:ℝ) ≤ t := by positivity
  have : 1 / 4 * (k:ℝ) * Real.logb 2 (Real.logb 2 (n:ℝ)) ≤ 1 / 4 * (k:ℝ) * ((t:ℝ) + 1) :=
    mul_le_mul_of_nonneg_left hlog3 (by positivity)
  nlinarith

end OMA.X90W6

theorem OMA.solution : type_of% @OMA.S_mo_302342.main :=
  ⟨OMA.X90W6.lower_part, OMA.X90W6.upper_part⟩
