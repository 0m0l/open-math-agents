import OMAReductions.R_arxiv_2107_09838_R1_H1_R1_H2_R1

/-! Integer certificate for Sahi's correlation on incomparable triples and
quadruples of lower events on three fair bits. The twenty lower events are
encoded by masks on the eight points. Each permutation contributes the
product of its cycle intersection cardinalities, with an integer power of
eight to clear the normalization.
-/

namespace SahiThreeBitsDirect

open Equiv Finset

private def bitWord (x : Fin 3 → Bool) : ℕ :=
  (if x 0 then 1 else 0) + (if x 1 then 2 else 0) + (if x 2 then 4 else 0)

private def maskSet (m : ℕ) : Finset (Fin 3 → Bool) :=
  univ.filter (fun x => m.testBit (bitWord x))

private def masks : Fin 20 → ℕ :=
  ![0,1,3,5,7,15,17,19,21,23,31,51,55,63,85,87,95,119,127,255]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private lemma enumerate : ∀ s : Finset (Fin 3 → Bool),
    (∀ a b, (∀ i : Fin 3, a i ≤ b i) → b ∈ s → a ∈ s) →
    ∃ i : Fin 20, s = maskSet (masks i) := by
  decide +kernel

private def incomparable (i j : Fin 20) : Prop :=
  (masks i &&& masks j) ≠ masks i ∧ (masks i &&& masks j) ≠ masks j

local instance (i j : Fin 20) : Decidable (incomparable i j) := by
  unfold incomparable
  infer_instance

set_option maxRecDepth 4096 in
private lemma mask_incomparable : ∀ i j : Fin 20, incomparable i j ↔
    ¬ maskSet (masks i) ⊆ maskSet (masks j) ∧ ¬ maskSet (masks j) ⊆ maskSet (masks i) := by
  decide +kernel

private def orbit {n : ℕ} (σ : Perm (Fin n)) (i : Fin n) : Finset (Fin n) :=
  univ.filter fun j => ∃ k : Fin n.factorial, (σ ^ (k : ℕ)) i = j

private lemma mem_orbit {n : ℕ} (σ : Perm (Fin n)) (i j : Fin n) :
    j ∈ orbit σ i ↔ σ.SameCycle i j := by
  simp only [orbit, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨k, rfl⟩
    exact Perm.sameCycle_pow_right.mpr Perm.SameCycle.rfl
  · intro h
    obtain ⟨k, hk, h⟩ := h.exists_pow_eq'
    have horder : orderOf σ ≤ n.factorial := by
      simpa only [Fintype.card_perm, Fintype.card_fin] using
        (orderOf_le_card_univ (x := σ))
    exact ⟨⟨k, hk.trans_le horder⟩, h⟩

private def cycles {n : ℕ} (σ : Perm (Fin n)) : Finset (Finset (Fin n)) :=
  univ.image (orbit σ)

private lemma mem_cycles {n : ℕ} (σ : Perm (Fin n)) (c : Finset (Fin n)) :
    c ∈ cycles σ ↔ ∃ i, orbit σ i = c := by
  simp [cycles]

private lemma cycles_eq {n : ℕ} (σ : Perm (Fin n)) :
    cycles σ = OMA.S_arxiv_2107_09838.cycles σ := by
  classical
  have ho : orbit σ = (fun i => univ.filter (σ.SameCycle i)) := by
    funext i
    ext j
    simp [mem_orbit]
  change univ.image (orbit σ) = univ.image (fun i => univ.filter (σ.SameCycle i))
  rw [ho]

private def intersectionSize {n : ℕ} (g : Fin n → ℕ) (c : Finset (Fin n)) : ℕ :=
  (univ.filter fun x : Fin 3 → Bool => ∀ i ∈ c, (g i).testBit (bitWord x)).card

private def scaledScore (n : ℕ) (g : Fin n → ℕ) : ℤ :=
  ∑ σ : Perm (Fin n), (-1 : ℤ) ^ ((cycles σ).card - 1) *
    8 ^ (n - (cycles σ).card) * ∏ c ∈ cycles σ, (intersectionSize g c : ℤ)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private lemma fair3 : ∀ i j k : Fin 20, i < j → j < k →
    incomparable i j → incomparable i k → incomparable j k →
    0 ≤ scaledScore 3 (![masks i,masks j,masks k]) := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private lemma fair4 : ∀ i j k l : Fin 20, i < j → j < k → k < l →
    incomparable i j → incomparable i k → incomparable i l →
    incomparable j k → incomparable j l → incomparable k l →
    0 ≤ scaledScore 4 (![masks i,masks j,masks k,masks l]) := by
  decide +kernel

private noncomputable def event (m : ℕ) (x : Fin 3 → Bool) : ℝ :=
  (maskSet m : Set (Fin 3 → Bool)).indicator (fun _ => 1) x

private lemma intersection_mass {n : ℕ} (g : Fin n → ℕ) (c : Finset (Fin n)) :
    (∑ x, ∏ i ∈ c, event (g i) x) = (intersectionSize g c : ℝ) := by
  classical
  unfold intersectionSize
  rw [Finset.natCast_card_filter]
  apply Finset.sum_congr rfl
  intro x _
  by_cases h : ∀ i ∈ c, (g i).testBit (bitWord x)
  · rw [if_pos h]
    apply Finset.prod_eq_one
    intro i hi
    have hmem : x ∈ maskSet (g i) := by simpa [maskSet] using h i hi
    simp [event, hmem]
  · rw [if_neg h]
    obtain ⟨i, hi, hfalse⟩ : ∃ i ∈ c, ¬ (g i).testBit (bitWord x) := by
      push_neg at h
      exact h
    apply Finset.prod_eq_zero hi
    have hmem : x ∉ maskSet (g i) := by simpa [maskSet] using hfalse
    simp [event, hmem]

private noncomputable def correlation {n : ℕ} (f : Fin n → (Fin 3 → Bool) → ℝ) : ℝ :=
  ∑ σ : Perm (Fin n), (-1 : ℝ) ^ ((cycles σ).card - 1) *
    ∏ c ∈ cycles σ, (∑ x, ∏ i ∈ c, f i x) / 8

private lemma score_matches (n : ℕ) (g : Fin n → ℕ) :
    (scaledScore n g : ℝ) = (8 : ℝ) ^ n * correlation (fun i => event (g i)) := by
  classical
  unfold scaledScore correlation
  push_cast
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro σ _
  simp only [intersection_mass, Finset.prod_div_distrib, Finset.prod_const]
  have hcard : (cycles σ).card ≤ n := by
    unfold cycles
    exact Finset.card_image_le.trans (by simp)
  have hpow : (8 : ℝ) ^ n = 8 ^ (n - (cycles σ).card) * 8 ^ (cycles σ).card := by
    rw [← pow_add, Nat.sub_add_cancel hcard]
  rw [hpow]
  field_simp <;> ring

private lemma orbit_congr {n : ℕ} (e σ : Perm (Fin n)) (i : Fin n) :
    orbit (e * σ * e⁻¹) (e i) = (orbit σ i).map e.toEmbedding := by
  ext y
  obtain ⟨j, rfl⟩ := e.surjective y
  rw [mem_orbit, Perm.sameCycle_conj]
  change σ.SameCycle (e.symm (e i)) (e.symm (e j)) ↔ e j ∈ (orbit σ i).map e.toEmbedding
  rw [e.symm_apply_apply i, e.symm_apply_apply j, ← mem_orbit σ i j, Finset.mem_map]
  constructor
  · intro h
    exact ⟨j, h, rfl⟩
  · rintro ⟨k, hk, hkj⟩
    exact (e.injective hkj) ▸ hk

private lemma cycles_congr {n : ℕ} (e σ : Perm (Fin n)) :
    cycles (e * σ * e⁻¹) = (cycles σ).map (Finset.mapEmbedding e.toEmbedding).toEmbedding := by
  ext c
  rw [mem_cycles, Finset.mem_map]
  constructor
  · rintro ⟨y, hy⟩
    obtain ⟨i, rfl⟩ := e.surjective y
    exact ⟨orbit σ i, (mem_cycles σ _).2 ⟨i, rfl⟩, (orbit_congr e σ i).symm.trans hy⟩
  · rintro ⟨b, hb, rfl⟩
    obtain ⟨i, rfl⟩ := (mem_cycles σ _).1 hb
    exact ⟨e i, orbit_congr e σ i⟩

private lemma correlation_congr {n : ℕ} (e : Perm (Fin n)) (f : Fin n → (Fin 3 → Bool) → ℝ) :
    correlation (f ∘ e.symm) = correlation f := by
  unfold correlation
  symm
  apply Fintype.sum_equiv (e.permCongr)
  intro σ
  have he : e.permCongr σ = e * σ * e⁻¹ := Equiv.ext (fun _ => rfl)
  rw [he, cycles_congr, Finset.card_map, Finset.prod_map]
  congr 1
  apply Finset.prod_congr rfl
  intro c _
  change (∑ x, ∏ i ∈ c, f i x) / 8 =
    (∑ x, ∏ i ∈ c.map e.toEmbedding, f (e.symm i) x) / 8
  simp only [Finset.prod_map, Equiv.toEmbedding_apply, Equiv.symm_apply_apply]

private lemma sorted_certificate (n : ℕ) (hn : 3 ≤ n) (hn' : n ≤ 4) (m : Fin n → Fin 20)
    (hmono : StrictMono m) (hInc : ∀ i j, i ≠ j → incomparable (m i) (m j)) :
    0 ≤ scaledScore n (masks ∘ m) := by
  obtain rfl | rfl : n = 3 ∨ n = 4 := by omega
  · have hEq : masks ∘ m = ![masks (m 0),masks (m 1),masks (m 2)] := by
      funext i; fin_cases i <;> rfl
    rw [hEq]
    exact fair3 (m 0) (m 1) (m 2) (hmono (by decide)) (hmono (by decide))
      (hInc 0 1 (by decide)) (hInc 0 2 (by decide)) (hInc 1 2 (by decide))
  · have hEq : masks ∘ m = ![masks (m 0),masks (m 1),masks (m 2),masks (m 3)] := by
      funext i; fin_cases i <;> rfl
    rw [hEq]
    exact fair4 (m 0) (m 1) (m 2) (m 3) (hmono (by decide)) (hmono (by decide)) (hmono (by decide))
      (hInc 0 1 (by decide)) (hInc 0 2 (by decide)) (hInc 0 3 (by decide))
      (hInc 1 2 (by decide)) (hInc 1 3 (by decide)) (hInc 2 3 (by decide))

theorem three_bit_incomparable : OMA.R_arxiv_2107_09838_R1_H1_R1_H2_R1.H1 := by
  classical
  intro n A hn hn' hA hInc
  let F (i : Fin n) : Finset (Fin 3 → Bool) := univ.filter (fun b => b ∈ A i)
  have hF (i : Fin n) (b : Fin 3 → Bool) : b ∈ F i ↔ b ∈ A i := by simp [F]
  choose code hc using fun i => enumerate (F i) fun x y hxy hy =>
    (hF i x).mpr (hA i hxy ((hF i y).mp hy))
  have hset (i : Fin n) : A i = (maskSet (masks (code i)) : Set (Fin 3 → Bool)) := by
    ext b
    rw [← hc i]
    exact (hF i b).symm
  have hinj : Function.Injective code := by
    intro i j h
    by_contra hne
    exact hInc i j hne (by rw [hset i, hset j, h])
  let S := univ.image code
  have hcard : S.card = n := by
    dsimp only [S]
    rw [Finset.card_image_of_injective _ hinj]
    simp
  let byIndex (i : Fin n) : S := ⟨code i, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩
  have hbi : Function.Bijective byIndex := by
    refine ⟨fun i j h => hinj (congrArg Subtype.val h), ?_⟩
    rintro ⟨x, hx⟩
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hx
    exact ⟨i, Subtype.ext hi⟩
  let order := S.orderIsoOfFin hcard
  let e := (Equiv.ofBijective byIndex hbi).trans order.symm.toEquiv
  let m (i : Fin n) : Fin 20 := order i
  have hmono : StrictMono m := fun _ _ h => order.strictMono h
  have hm (i : Fin n) : code (e.symm i) = m i := by
    change (byIndex (e.symm i)).val = (order i).val
    have h := e.apply_symm_apply i
    change order.symm (byIndex (e.symm i)) = i at h
    exact congrArg Subtype.val (order.symm.injective (h.trans (order.symm_apply_apply i).symm))
  have hsort (i : Fin n) : A (e.symm i) = (maskSet (masks (m i)) : Set (Fin 3 → Bool)) := by
    rw [hset, hm]
  have hIncomparable (i j : Fin n) (hij : i ≠ j) :
      ¬maskSet (masks (m i)) ⊆ maskSet (masks (m j)) := by
    intro h
    apply hInc (e.symm i) (e.symm j) (fun h => hij (e.symm.injective h))
    rw [hsort i, hsort j]
    exact h
  have hCheck := sorted_certificate n hn hn' m hmono (fun i j hij =>
    (mask_incomparable (m i) (m j)).2 ⟨hIncomparable i j hij, hIncomparable j i (Ne.symm hij)⟩)
  have hnR : (0 : ℝ) ≤ (scaledScore n (masks ∘ m) : ℝ) := by exact_mod_cast hCheck
  rw [score_matches n (masks ∘ m)] at hnR
  have hCorr : 0 ≤ correlation (fun i => event ((masks ∘ m) i)) := by
    by_contra! h
    exact (not_lt_of_ge hnR) (mul_neg_of_pos_of_neg (by positivity) h)
  let f (i : Fin n) (b : Fin 3 → Bool) : ℝ := (A i).indicator (fun _ => 1) b
  have hfunc : (fun i => event ((masks ∘ m) i)) = f ∘ e.symm := by
    funext i b
    simp only [Function.comp_apply, event, f, hsort]
  rw [hfunc, correlation_congr] at hCorr
  rw [show (2 : ℝ)^3 = 8 by norm_num]
  simpa only [correlation, f, cycles_eq] using hCorr

end SahiThreeBitsDirect

theorem OMA.solution : OMA.R_arxiv_2107_09838_R1_H1_R1_H2_R1.H1 :=
  SahiThreeBitsDirect.three_bit_incomparable
