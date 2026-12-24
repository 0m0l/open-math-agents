import OMAStatements.S_mo_459435
import Mathlib

open OMA.S_mo_459435

namespace OMA.Deep459435

variable {n : ℕ}

lemma sum_unitChip (v : V n) : ∑ z, unitChip v z = 1 := by
  simp [unitChip]

lemma sum_mul_unitChip (k : C n) (w : V n) : ∑ z, k z * unitChip w z = k w := by
  simp [unitChip]

lemma flow_apply (O : Finset (V n × V n)) (a : C n) (z : V n) :
    flow O a z = ∑ e ∈ O, (a e.1 - a e.2) * (unitChip e.2 z - unitChip e.1 z) := by
  simp only [flow, Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]

lemma sum_flow (O : Finset (V n × V n)) (a : C n) : ∑ z, flow O a z = 0 := by
  simp only [flow_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro e _
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, sum_unitChip, sum_unitChip, sub_self, mul_zero]

lemma sum_move (O : Finset (V n × V n)) (L : Finset (Finset (V n))) (v : V n)
    (r : Finset (V n) → V n) : ∑ z, move O L v r z = 0 := by
  unfold move
  simp only [Pi.add_apply, Finset.sum_add_distrib, sum_flow, zero_add, Finset.sum_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro e _
  split_ifs
  · simp only [Pi.sub_apply, Finset.sum_sub_distrib, sum_unitChip, sub_self]
  · simp

lemma flow_sub (O : Finset (V n × V n)) (a b : C n) : flow O (a - b) = flow O a - flow O b := by
  funext z
  simp only [Pi.sub_apply, flow_apply, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro e _
  ring

lemma flow_zero (O : Finset (V n × V n)) : flow O 0 = 0 := by
  funext z
  simp [flow_apply]

lemma energy (O : Finset (V n × V n)) (k : C n) :
    ∑ z, k z * flow O k z = -∑ e ∈ O, (k e.1 - k e.2) ^ 2 := by
  simp only [flow_apply, Finset.mul_sum]
  rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro e _
  have : ∀ z, k z * ((k e.1 - k e.2) * (unitChip e.2 z - unitChip e.1 z)) =
      (k e.1 - k e.2) * (k z * unitChip e.2 z) - (k e.1 - k e.2) * (k z * unitChip e.1 z) := by
    intro z; ring
  simp_rw [this]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, sum_mul_unitChip,
    sum_mul_unitChip]
  ring

lemma key (O : Finset (V n × V n)) (k : C n) (a b : V n) (hab : a ≠ b) (ha : k a = 0)
    (hb : k b = 0) : flow O k ≠ unitChip a - unitChip b := by
  intro h
  have h1 : ∑ z, k z * flow O k z = 0 := by
    rw [h]
    simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib, sum_mul_unitChip, ha, hb, sub_self]
  rw [energy, neg_eq_zero] at h1
  have h2 : ∀ e ∈ O, k e.1 - k e.2 = 0 := by
    intro e he
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun e _ => sq_nonneg (k e.1 - k e.2))).mp h1 e he
    exact (pow_eq_zero_iff two_ne_zero).mp this
  have h3 : flow O k = 0 := by
    unfold flow
    apply Finset.sum_eq_zero
    intro e he
    rw [h2 e he, zero_smul]
  have h4 := congrFun h a
  rw [h3] at h4
  simp [unitChip, hab] at h4

def P (O : Finset (V n × V n)) (L : Finset (Finset (V n))) (c : C n) : Prop :=
  ∃ k : C n, (∀ e ∈ L, ∀ z ∈ e, k z = 0) ∧ c = flow O k

lemma two_others (e : Finset (V n)) (he : 3 ≤ e.card) (v : V n) :
    ∃ a ∈ e, ∃ b ∈ e, a ≠ v ∧ b ≠ v ∧ a ≠ b := by
  have h2 : 1 < (e.erase v).card := by
    have := Finset.pred_card_le_card_erase (s := e) (a := v); omega
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp h2
  exact ⟨a, Finset.mem_of_mem_erase ha, b, Finset.mem_of_mem_erase hb,
    Finset.ne_of_mem_erase ha, Finset.ne_of_mem_erase hb, hab⟩

lemma two_valid {O : Finset (V n × V n)} {L : Finset (Finset (V n))}
    (hL : ∀ e ∈ L, 3 ≤ e.card) {e : Finset (V n)} (he : e ∈ L) {v : V n} (hv : v ∈ e) :
    ∃ r1 r2 : Finset (V n) → V n, ∃ a b : V n, Valid L v r1 ∧ Valid L v r2 ∧ a ∈ e ∧ b ∈ e ∧
      a ≠ b ∧ move O L v r1 - move O L v r2 = unitChip a - unitChip b := by
  have hsel : ∀ f : Finset (V n), ∃ x : V n, f ∈ L → v ∈ f → x ∈ f ∧ x ≠ v := by
    intro f
    by_cases hf : f ∈ L
    · obtain ⟨x, hx, _, _, hxv, _, _⟩ := two_others f (hL f hf) v
      exact ⟨x, fun _ _ => ⟨hx, hxv⟩⟩
    · exact ⟨v, fun h => absurd h hf⟩
  choose r0 hr0 using hsel
  obtain ⟨a, ha, b, hb, hav, hbv, hab⟩ := two_others e (hL e he) v
  have hvalid : ∀ x ∈ e, x ≠ v → Valid L v (Function.update r0 e x) := by
    intro x hx hxv f hf hvf
    by_cases hfe : f = e
    · subst hfe; simp [hx, hxv]
    · rw [Function.update_of_ne hfe]; exact hr0 f hf hvf
  let R : C n := ∑ f ∈ L.erase e, if v ∈ f then unitChip (r0 f) - unitChip v else 0
  have hmove : ∀ x, move O L v (Function.update r0 e x) =
      flow O (unitChip v) + R + (unitChip x - unitChip v) := by
    intro x
    unfold move
    rw [← Finset.add_sum_erase L _ he]
    simp only [Function.update_self, if_pos hv]
    have : (∑ f ∈ L.erase e, if v ∈ f then unitChip (Function.update r0 e x f) - unitChip v else 0)
        = R := by
      apply Finset.sum_congr rfl
      intro f hf
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hf)]
    rw [this]
    abel
  refine ⟨Function.update r0 e a, Function.update r0 e b, a, b, hvalid a ha hav, hvalid b hb hbv,
    ha, hb, hab, ?_⟩
  rw [hmove, hmove]
  abel

lemma force_inv {O : Finset (V n × V n)} {L : Finset (Finset (V n))}
    (hL : ∀ e ∈ L, 3 ≤ e.card) (c : C n) (hc : Force O L c) : ∑ z, c z = 0 → P O L c := by
  induction hc with
  | stop c h =>
    intro hs
    have hc0 : c = 0 := funext fun z =>
      (Finset.sum_eq_zero_iff_of_nonneg (fun z _ => h z)).mp hs z (Finset.mem_univ z)
    exact ⟨0, fun _ _ _ _ => rfl, by rw [hc0, flow_zero]⟩
  | step c v h ih =>
    intro hs
    have hsum : ∀ r, ∑ z, (c + move O L v r) z = 0 := by
      intro r
      simp only [Pi.add_apply, Finset.sum_add_distrib, hs, sum_move, add_zero]
    by_cases hv : ∃ e ∈ L, v ∈ e
    · exfalso
      obtain ⟨e, he, hve⟩ := hv
      obtain ⟨r1, r2, a, b, hr1, hr2, ha, hb, hab, hdiff⟩ := two_valid (O := O) hL he hve
      obtain ⟨k1, hk1, h1⟩ := ih r1 hr1 (hsum r1)
      obtain ⟨k2, hk2, h2⟩ := ih r2 hr2 (hsum r2)
      apply key O (k1 - k2) a b hab (by simp [hk1 e he a ha, hk2 e he a ha])
        (by simp [hk1 e he b hb, hk2 e he b hb])
      rw [flow_sub, ← h1, ← h2, ← hdiff]
      abel
    · have hv' : ∀ e ∈ L, v ∉ e := fun e he hve => hv ⟨e, he, hve⟩
      have hvalid : Valid L v (fun _ => v) := fun e he hve => absurd hve (hv' e he)
      have hm : move O L v (fun _ => v) = flow O (unitChip v) := by
        unfold move
        rw [Finset.sum_eq_zero (fun e he => if_neg (hv' e he)), add_zero]
      obtain ⟨k, hk, h1⟩ := ih _ hvalid (hsum _)
      refine ⟨k - unitChip v, ?_, ?_⟩
      · intro e he z hz
        have hzv : z ≠ v := fun h => hv' e he (h ▸ hz)
        simp [hk e he z hz, unitChip, hzv]
      · rw [flow_sub, ← h1, hm]
        abel

lemma solo_force_empty (O : Finset (V n × V n)) (c : C n) (h : Solo O ∅ c) : Force O ∅ c := by
  induction h with
  | stop c h => exact Force.stop c h
  | step c v r hr h ih =>
    apply Force.step c v
    intro r' _
    have : move O ∅ v r' = move O ∅ v r := by simp [move]
    rw [this]
    exact ih

end OMA.Deep459435

open OMA.S_mo_459435 OMA.Deep459435 in
theorem OMA.solution : type_of% @OMA.S_mo_459435.main := by
  intro n O L hO hL
  constructor
  · rintro ⟨c, hs, hf⟩
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    subst hne
    exact hf (solo_force_empty O c hs)
  · rintro ⟨e, he⟩
    obtain ⟨v, hv⟩ : ∃ v, v ∈ e := Finset.card_pos.mp (by have := hL e he; omega)
    obtain ⟨r1, r2, a, b, hr1, hr2, ha, hb, hab, hdiff⟩ := two_valid (O := O) hL he hv
    by_contra hall
    have hall' : ∀ c, Solo O L c → Force O L c := fun c hs => by_contra fun hf => hall ⟨c, hs, hf⟩
    have s1 : Solo O L (-move O L v r1) := Solo.step _ v r1 hr1 (Solo.stop _ (by simp))
    have s2 : Solo O L (-move O L v r2) := Solo.step _ v r2 hr2 (Solo.stop _ (by simp))
    have hs1 : ∑ z, (-move O L v r1) z = 0 := by simp [sum_move]
    have hs2 : ∑ z, (-move O L v r2) z = 0 := by simp [sum_move]
    obtain ⟨k1, hk1, h1⟩ := force_inv hL _ (hall' _ s1) hs1
    obtain ⟨k2, hk2, h2⟩ := force_inv hL _ (hall' _ s2) hs2
    apply key O (k2 - k1) a b hab (by simp [hk1 e he a ha, hk2 e he a ha])
      (by simp [hk1 e he b hb, hk2 e he b hb])
    rw [flow_sub, ← h1, ← h2, ← hdiff]
    abel
