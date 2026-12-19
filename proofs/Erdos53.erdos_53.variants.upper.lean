import FormalConjectures.ErdosProblems.«53»

section
open Finset Real
open scoped Classical

private lemma ni (j : ℕ) (hj : 2 ≤ j) : 4 * j * 2 ^ j + 4 * j + 1 ≤ 16 ^ j := by
  induction j, hj using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have := Nat.pow_le_pow_left (by decide : 2 ≤ 16) n; have := Nat.le_mul_of_pos_left (2 ^ n) (by omega : 0 < n); rw [pow_succ, pow_succ]; nlinarith

private lemma pb (j : ℕ) (hj : 2 ≤ j) : 2 ^ j ≤ Nat.primeCounting (16 ^ j) := by
  have h := Chebyshev.pi_ge (16 ^ j)
  have hpos : (0 : ℝ) < log ((16 : ℕ) ^ j : ℕ) := log_pos (by exact_mod_cast Nat.one_lt_pow (by omega) (by decide : 1 < 16))
  have hlog : log (((16 ^ j : ℕ) : ℝ)) = 4 * j * log 2 := by push_cast; rw [log_pow, show (16 : ℝ) = 2 ^ 4 by norm_num, log_pow]; push_cast; ring
  have hlog2 : log (((16 ^ j : ℕ) : ℝ) + 1) ≤ (4 * j + 1) * log 2 :=
    (log_le_log (by positivity) (by push_cast; rw [pow_succ, pow_mul]; norm_num; linarith [one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 16) (n := j)] : ((16 ^ j : ℕ) : ℝ) + 1 ≤ 2 ^ (4 * j + 1))).trans_eq (by rw [log_pow]; push_cast; ring)
  have hn' : (4 * j * 2 ^ j + 4 * j + 1 : ℝ) ≤ 16 ^ j := by exact_mod_cast ni j hj
  have key : ((2 ^ j : ℕ) : ℝ) ≤ ((16 ^ j : ℕ) * log 2 - log ((16 ^ j : ℕ) + 1)) / log ((16 ^ j : ℕ) : ℝ) := by
    rw [le_div_iff₀ hpos, hlog]; have : ((16 ^ j : ℕ) : ℝ) = 16 ^ j := by push_cast; rfl
    rw [this] at hlog2 ⊢; push_cast; nlinarith [mul_le_mul_of_nonneg_right hn' (log_pos (by norm_num : (1 : ℝ) < 2)).le]
  exact_mod_cast key.trans h

private def En (Q : Finset ℕ) {t : ℕ} (e : Q → Fin t) : ℕ := ∏ p : Q, (p : ℕ) ^ (e p : ℕ)

private lemma ef (Q : Finset ℕ) {t : ℕ} (hQ : ∀ p ∈ Q, p.Prime) (e : Q → Fin t) (q : Q) : (En Q e).factorization q = e q := by
  unfold En; rw [Nat.factorization_prod fun (p : Q) _ => pow_ne_zero _ (hQ p p.2).ne_zero, Finsupp.finsetSum_apply]
  simp_rw [Nat.Prime.factorization_pow (hQ _ (Subtype.prop _)), Finsupp.single_apply]
  rw [sum_eq_single q]
  · simp
  · intro b _ hb; rw [if_neg]; exact fun h => hb (Subtype.ext h)
  · simp

private lemma ei (Q : Finset ℕ) {t : ℕ} (hQ : ∀ p ∈ Q, p.Prime) : Function.Injective (En Q (t := t)) := fun e e' h =>
  funext fun q => Fin.ext (by rw [← ef Q hQ e q, ← ef Q hQ e' q, h])

private lemma el (Q : Finset ℕ) {t B : ℕ} (hB1 : 1 ≤ B) (hB : ∀ p ∈ Q, p ≤ B) (e : Q → Fin t) : En Q e ≤ B ^ (t * #Q) :=
  (prod_le_pow_card (univ : Finset Q) _ (B ^ t) fun p _ => (Nat.pow_le_pow_left (hB p p.2) _).trans (Nat.pow_le_pow_right hB1 (e p).2.le)).trans_eq (by rw [card_univ, Fintype.card_coe, pow_mul])

private def A (Q : Finset ℕ) (t : ℕ) : Finset ℤ := (univ : Finset (Q → Fin t)).image fun e => ((En Q e : ℕ) : ℤ)

private lemma Ac (Q : Finset ℕ) {t : ℕ} (hQ : ∀ p ∈ Q, p.Prime) : #(A Q t) = t ^ #Q := by
  unfold A; rw [card_image_of_injective _ (fun _ _ h => ei Q hQ (Nat.cast_injective h)), card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]

private lemma pf (Q : Finset ℕ) {t : ℕ} (S : Finset ℤ) (hS : S ⊆ A Q t) : ∃ f : Q → ℕ, (∀ p, f p ≤ #S * t) ∧ ∏ b ∈ S, b = ∏ p : Q, ((p : ℕ) : ℤ) ^ (f p) := by
  induction S using Finset.induction_on with
  | empty => exact ⟨fun _ => 0, fun _ => by simp, by simp⟩
  | insert a S ha ih =>
    obtain ⟨f, hf, hprod⟩ := ih ((subset_insert _ _).trans hS)
    obtain ⟨e, -, rfl⟩ := mem_image.1 (hS (mem_insert_self _ _))
    refine ⟨fun p => f p + e p, fun p => by rw [card_insert_of_notMem ha]; have := (e p).2; have := hf p; nlinarith, ?_⟩
    rw [prod_insert ha, hprod]; unfold En; push_cast; rw [← prod_mul_distrib]; exact prod_congr rfl fun p _ => by rw [pow_add, mul_comm]

private lemma cSP (Q : Finset ℕ) {t B : ℕ} (hB1 : 1 ≤ B) (hB : ∀ p ∈ Q, p ≤ B) :
    #(Erdos53.sumsAndProducts (A Q t)) ≤ (#(A Q t) * B ^ (t * #Q) + 1) + (#(A Q t) * t + 1) ^ #Q := by
  unfold Erdos53.sumsAndProducts; refine (card_union_le _ _).trans (Nat.add_le_add ?_ ?_)
  · have hsub : ((A Q t).powerset.erase ∅).image (fun S => ∑ b ∈ S, b) ⊆ Icc (0 : ℤ) ((#(A Q t) * B ^ (t * #Q) : ℕ) : ℤ) := fun x hx => by
      obtain ⟨S, hS, rfl⟩ := mem_image.1 hx; have hS' : S ⊆ A Q t := mem_powerset.1 (mem_of_mem_erase hS)
      have hb b (hb : b ∈ S) : 0 ≤ b ∧ b ≤ ((B ^ (t * #Q) : ℕ) : ℤ) := by obtain ⟨e, -, rfl⟩ := mem_image.1 (hS' hb); exact ⟨by positivity, by exact_mod_cast el Q hB1 hB e⟩
      refine mem_Icc.2 ⟨sum_nonneg fun b hb2 => (hb b hb2).1, (sum_le_card_nsmul _ _ _ fun b hb' => (hb b hb').2).trans ?_⟩
      rw [nsmul_eq_mul]; push_cast; exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_card hS') (by positivity)
    exact (card_le_card hsub).trans (by rw [Int.card_Icc]; omega)
  · set T := #(A Q t) * t + 1
    have hsub : ((A Q t).powerset.erase ∅).image (fun S => ∏ b ∈ S, b) ⊆ (univ : Finset (Q → Fin T)).image (fun f => ∏ p : Q, ((p : ℕ) : ℤ) ^ (f p : ℕ)) := fun x hx => by
      obtain ⟨S, hS, rfl⟩ := mem_image.1 hx; have hS' : S ⊆ A Q t := mem_powerset.1 (mem_of_mem_erase hS)
      obtain ⟨f, hf, hprod⟩ := pf Q S hS'
      exact mem_image.2 ⟨fun p => ⟨f p, by have := hf p; have := Nat.mul_le_mul_right t (card_le_card hS'); omega⟩, mem_univ _, hprod.symm⟩
    exact ((card_le_card hsub).trans card_image_le).trans_eq (by rw [card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe])

private lemma nb (k : ℕ) (hk : 4 ≤ k) : (k ^ k * (k ^ 4) ^ (k * k) + 1) + (k ^ k * k + 1) ^ k ≤ k ^ (6 * (k * k)) := by
  have hk1 : 1 ≤ k := by omega
  have hkk : k ≤ k * k := Nat.le_mul_of_pos_left k (by omega)
  have e1 : k ^ k * (k ^ 4) ^ (k * k) ≤ k ^ (5 * (k * k)) := by rw [← pow_mul, ← pow_add]; exact Nat.pow_le_pow_right hk1 (by omega)
  have e2 : k ^ k * k + 1 ≤ k ^ (k + 2) := by have : 1 ≤ k ^ k * k := Nat.one_le_iff_ne_zero.2 (by positivity); rw [pow_succ, pow_succ]; nlinarith
  have e3 : (k ^ k * k + 1) ^ k ≤ k ^ (5 * (k * k)) := (Nat.pow_le_pow_left e2 _).trans ((pow_mul k (k + 2) k).symm.le.trans (Nat.pow_le_pow_right hk1 (by nlinarith)))
  have e4 : 1 ≤ k ^ (5 * (k * k)) := Nat.one_le_pow _ _ (by omega)
  have e5 : 4 ≤ k ^ (k * k) := hk.trans ((pow_one k).symm.le.trans (Nat.pow_le_pow_right hk1 (by nlinarith : 1 ≤ k * k)))
  exact (by omega : _ ≤ 3 * k ^ (5 * (k * k))).trans ((Nat.mul_le_mul_right _ (by omega : 3 ≤ k ^ (k * k))).trans_eq (by rw [← pow_add]; ring_nf))

private lemma rb (k : ℕ) (hk : 4 ≤ k) : ((k ^ (6 * (k * k)) : ℕ) : ℝ) ≤ exp (12 * log ((k ^ k : ℕ) : ℝ) ^ 2 / log (log ((k ^ k : ℕ) : ℝ))) := by
  have hk0 : (4 : ℝ) ≤ k := by exact_mod_cast hk
  have hkpos : (0 : ℝ) < k := by linarith
  have hlk : 1 < log k := by
    have := log_le_log (by norm_num) hk0
    have h4 : (1 : ℝ) < log 4 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow]; have := log_two_gt_d9; push_cast; linarith
    linarith
  have hL : log ((k ^ k : ℕ) : ℝ) = k * log k := by push_cast; rw [log_pow]
  set L := (k : ℝ) * log k with hLdef; have hL1 : 1 < L := by nlinarith
  have hLL : log L ≤ 2 * log k := (log_le_log (by linarith) (by have := log_le_sub_one_of_pos hkpos; rw [hLdef, sq]; exact mul_le_mul_of_nonneg_left (by linarith) hkpos.le : L ≤ (k : ℝ) ^ 2)).trans_eq (by rw [log_pow]; push_cast; ring)
  have lhs : ((k ^ (6 * (k * k)) : ℕ) : ℝ) = exp (6 * (k * k) * log k) := by
    rw [Nat.cast_pow]; conv_lhs => rw [← exp_log hkpos]
    rw [← exp_nat_mul]; congr 1; push_cast; ring
  rw [hL, lhs, exp_le_exp, le_div_iff₀ (log_pos hL1)]
  have hlog0 : 0 < log k := by linarith
  exact (mul_le_mul_of_nonneg_left hLL (by positivity)).trans_eq (by rw [hLdef]; ring)

theorem OMA.solution : type_of% @Erdos53.erdos_53.variants.upper := ⟨12, by norm_num, fun N => by
  set Q := (range (16 ^ (N + 2) + 1)).filter Nat.Prime
  have hQ p (hp : p ∈ Q) : p.Prime := (mem_filter.1 hp).2
  have hk : 2 ^ (N + 2) ≤ #Q := by
    convert pb (N + 2) (by omega)
    rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
  have h16 : 16 ^ (N + 2) ≤ #Q ^ 4 := by rw [show 16 = 2 ^ 4 by rfl, ← pow_mul, mul_comm, pow_mul]; exact Nat.pow_le_pow_left hk 4
  have h4 : 4 ≤ #Q := (Nat.pow_le_pow_right two_pos (by omega) : 2 ^ 2 ≤ _).trans hk
  refine ⟨A Q #Q, ?_, ?_⟩
  · rw [Ac Q hQ]; have := Nat.lt_two_pow_self (n := N)
    have : 2 ^ N ≤ 16 ^ (N + 2) := (Nat.pow_le_pow_left (by decide) N).trans (Nat.pow_le_pow_right (by decide) (by omega))
    have := Nat.pow_le_pow_right (by omega : 0 < #Q) h4; omega
  · have hc := cSP Q (t := #Q) (Nat.one_le_pow _ _ (by omega)) fun p hp => (Nat.lt_succ_iff.1 (mem_range.1 (mem_filter.1 hp).1)).trans h16
    rw [Ac Q hQ] at hc ⊢; exact le_trans (by exact_mod_cast hc.trans (nb _ h4)) (rb _ h4)⟩

end
