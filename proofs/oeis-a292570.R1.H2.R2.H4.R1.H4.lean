import OMAReductions.R_oeis_a292570_R1_H2_R2_H4_R1
import Mathlib

-- Credit: @vincentmstark-spec

namespace A2
def addD : List ℕ → List ℕ → ℕ → List ℕ
  | d :: ds, e :: es, c => (d + e + c) % 10 :: addD ds es ((d + e + c) / 10)
  | _, _, _ => []
def addE : List ℕ → List ℕ → ℕ → ℕ
  | d :: ds, e :: es, c => addE ds es ((d + e + c) / 10)
  | _, _, c => c
theorem addD_spec : ∀ (l m : List ℕ) (c : ℕ), l.length = m.length →
    Nat.ofDigits 10 l + Nat.ofDigits 10 m + c =
      Nat.ofDigits 10 (addD l m c) + 10 ^ l.length * addE l m c
  | [], [], c, _ => by simp [addD, addE]
  | d :: ds, e :: es, c, h => by
    have h' : ds.length = es.length := by simpa using h
    have ih := addD_spec ds es ((d + e + c) / 10) h'
    simp only [addD, addE, Nat.ofDigits_cons, List.length_cons, pow_succ]
    have := Nat.mod_add_div (d + e + c) 10
    nlinarith [ih]
  | [], _ :: _, _, h => by simp at h
  | _ :: _, [], _, h => by simp at h
theorem addD_length : ∀ (l m : List ℕ) (c : ℕ), l.length = m.length → (addD l m c).length = l.length
  | [], [], _, _ => rfl
  | d :: ds, e :: es, c, h => by simp [addD, addD_length ds es _ (by simpa using h)]
  | [], _ :: _, _, h => by simp at h
  | _ :: _, [], _, h => by simp at h
theorem addD_lt : ∀ (l m : List ℕ) (c : ℕ), ∀ y ∈ addD l m c, y < 10
  | [], _, _ => by simp [addD]
  | _ :: _, [], _ => by simp [addD]
  | d :: ds, e :: es, c => by
    intro y hy
    simp only [addD, List.mem_cons] at hy
    rcases hy with rfl | hy
    · exact Nat.mod_lt _ (by norm_num)
    · exact addD_lt ds es _ y hy
def dco (p t k cb s c : ℕ) : ℕ :=
  if s < p then (if cb.testBit s then 1 else 0) else if s < p + t then c else if s < p + t + k then 0 else 1
def keyOf (p t k cb : ℕ) : List ℕ → ℕ → ℕ
  | [], _ => 0
  | s :: ss, c => (if s < p ∧ c = 1 then 2 ^ s else 0) ||| keyOf p t k cb ss (dco p t k cb s c)
def cend (p t k cb : ℕ) : List ℕ → ℕ → ℕ
  | [], c => c
  | s :: ss, c => cend p t k cb ss (dco p t k cb s c)
def outS (p t k cb : ℕ) (mt : ℕ → ℕ) : List ℕ → List ℕ → ℕ → List ℕ
  | d :: ds, s :: ss, c => (d + mt s + c) % 10 :: outS p t k cb mt ds ss (dco p t k cb s c)
  | _, _, _ => []
theorem dco_le (p t k cb s c : ℕ) (hc : c ≤ 1) : dco p t k cb s c ≤ 1 := by
  unfold dco; split_ifs <;> omega
theorem keyOf_bit_not_mem : ∀ (p t k cb : ℕ) (ss : List ℕ) (c j : ℕ), j ∉ ss →
    (keyOf p t k cb ss c).testBit j = false
  | _, _, _, _, [], _, _, _ => by simp [keyOf]
  | p, t, k, cb, s :: ss, c, j, hj => by
    simp only [List.mem_cons, not_or] at hj
    simp only [keyOf, Nat.testBit_or, keyOf_bit_not_mem p t k cb ss _ j hj.2, Bool.or_false]
    split_ifs
    · rw [Nat.testBit_two_pow]; simp [Ne.symm hj.1]
    · simp
def Cpt (p t k : ℕ) (iv mt : ℕ → ℕ) (d s : ℕ) : Prop :=
  d < 10 ∧ mt s < 10 ∧ (s < p → d = iv s) ∧ (p ≤ s → s < p + t → d + mt s = 9) ∧
    (p + t ≤ s → s < p + t + k → d + mt s ≤ 8) ∧ (p + t + k ≤ s → 10 ≤ d + mt s)
def PinOK (p cb : ℕ) (iv mt : ℕ → ℕ) (K : ℕ) : Prop :=
  ∀ s < p, (iv s + mt s + (if K.testBit s then 1 else 0)) / 10 = (if cb.testBit s then 1 else 0)
theorem chain : ∀ (p t k cb : ℕ) (iv mt : ℕ → ℕ) (K : ℕ) (l ss : List ℕ) (c : ℕ),
    c ≤ 1 → List.Forall₂ (Cpt p t k iv mt) l ss → ss.Nodup → PinOK p cb iv mt K →
    (∀ s ∈ ss, s < p → K.testBit s = (keyOf p t k cb ss c).testBit s) →
    addD l (ss.map mt) c = outS p t k cb mt l ss c ∧ addE l (ss.map mt) c = cend p t k cb ss c
  | _, _, _, _, _, _, _, [], [], c, _, _, _, _, _ => by simp [addD, addE, outS, cend]
  | p, t, k, cb, iv, mt, K, d :: ds, s :: ss, c, hc, hf, hn, hpin, hK => by
    rcases List.forall₂_cons.mp hf with ⟨hcpt, hf'⟩
    rcases List.nodup_cons.mp hn with ⟨hsn, hn'⟩
    obtain ⟨hd, hm, h1, h2, h3, h4⟩ := hcpt
    have hloc : (d + mt s + c) / 10 = dco p t k cb s c := by
      unfold dco
      by_cases hp : s < p
      · rw [if_pos hp]
        have hb : K.testBit s = decide (c = 1) := by
          rw [hK s (List.mem_cons_self) hp]
          simp only [keyOf, Nat.testBit_or, keyOf_bit_not_mem p t k cb ss _ s hsn, Bool.or_false]
          by_cases hc1 : c = 1
          · simp [hp, hc1, Nat.testBit_two_pow_self]
          · have : ¬ (s < p ∧ c = 1) := fun h => hc1 h.2
            simp [this, hc1]
        have := hpin s hp
        rw [hb, h1 hp] at *
        by_cases hc1 : c = 1
        · subst hc1; simpa using this
        · have : c = 0 := by omega
          subst this; simpa using this
      · rw [if_neg hp]
        by_cases ht : s < p + t
        · rw [if_pos ht]; have := h2 (by omega) ht; omega
        · rw [if_neg ht]
          by_cases hk : s < p + t + k
          · rw [if_pos hk]; have := h3 (by omega) hk; omega
          · rw [if_neg hk]; have := h4 (by omega); omega
    have ih := chain p t k cb iv mt K ds ss (dco p t k cb s c) (dco_le _ _ _ _ _ _ hc) hf' hn' hpin
      (by
        intro s' hs' hp'
        rw [hK s' (List.mem_cons_of_mem _ hs') hp']
        have hne : s' ≠ s := fun h => hsn (h ▸ hs')
        simp only [keyOf, Nat.testBit_or]
        split_ifs
        · rw [Nat.testBit_two_pow]; simp [Ne.symm hne]
        · simp)
    simp only [List.map_cons, addD, addE, outS, cend, hloc]
    exact ⟨by rw [ih.1], ih.2⟩
  | _, _, _, _, _, _, _, [], _ :: _, _, _, hf, _, _, _ => by simp at hf
  | _, _, _, _, _, _, _, _ :: _, [], _, _, hf, _, _, _ => by simp at hf
theorem outS_mem : ∀ (p t k cb : ℕ) (iv mt : ℕ → ℕ) (K : ℕ) (l ss : List ℕ) (c : ℕ),
    c ≤ 1 → List.Forall₂ (Cpt p t k iv mt) l ss → ss.Nodup →
    (∀ s ∈ ss, s < p → K.testBit s = (keyOf p t k cb ss c).testBit s) →
    ∀ s ∈ ss, s < p → (iv s + mt s + (if K.testBit s then 1 else 0)) % 10 ∈ outS p t k cb mt l ss c
  | _, _, _, _, _, _, _, [], [], _, _, _, _, _ => by simp
  | p, t, k, cb, iv, mt, K, d :: ds, s0 :: ss, c, hc, hf, hn, hK => by
    rcases List.forall₂_cons.mp hf with ⟨hcpt, hf'⟩
    rcases List.nodup_cons.mp hn with ⟨hsn, hn'⟩
    intro s hs hp
    rcases List.mem_cons.mp hs with rfl | hs'
    · have hb : K.testBit s = decide (c = 1) := by
        rw [hK s (List.mem_cons_self) hp]
        simp only [keyOf, Nat.testBit_or, keyOf_bit_not_mem p t k cb ss _ s hsn, Bool.or_false]
        by_cases hc1 : c = 1
        · simp [hp, hc1, Nat.testBit_two_pow_self]
        · have : ¬ (s < p ∧ c = 1) := fun h => hc1 h.2
          simp [this, hc1]
      simp only [outS, List.mem_cons]
      left
      rw [hb, ← hcpt.2.2.1 hp]
      by_cases hc1 : c = 1
      · simp [hc1]
      · have : c = 0 := by omega
        simp [this]
    · simp only [outS, List.mem_cons]
      right
      apply outS_mem p t k cb iv mt K ds ss _ (dco_le _ _ _ _ _ _ hc) hf' hn' _ s hs' hp
      intro s' hs'' hp'
      rw [hK s' (List.mem_cons_of_mem _ hs'') hp']
      have hne : s' ≠ s0 := fun h => hsn (h ▸ hs'')
      simp only [keyOf, Nat.testBit_or]
      split_ifs
      · rw [Nat.testBit_two_pow]; simp [Ne.symm hne]
      · simp
  | _, _, _, _, _, _, _, [], _ :: _, _, _, hf, _, _ => by simp at hf
  | _, _, _, _, _, _, _, _ :: _, [], _, _, hf, _, _ => by simp at hf
def pinArr (p t k cb : ℕ) : List ℕ → ℕ → ℕ
  | [], _ => 0
  | s :: ss, c => (if s < p then c else 0) + pinArr p t k cb ss (dco p t k cb s c)
def immArr (p t k cb : ℕ) : List ℕ → ℕ → ℕ
  | [], _ => 0
  | s :: ss, c => (if p + t ≤ s then c else 0) + immArr p t k cb ss (dco p t k cb s c)
def pinCar (p cb : ℕ) (ss : List ℕ) : ℕ := (ss.map (fun s => if s < p ∧ cb.testBit s then 1 else 0)).sum
def immCnt (lo : ℕ) (ss : List ℕ) : ℕ := (ss.map (fun s => if lo ≤ s then 1 else 0)).sum
theorem count_step (p t k cb s c : ℕ) (hc : c ≤ 1) :
    (if s < p then c else 0) + (if p + t ≤ s then c else 0) + dco p t k cb s c =
      c + (if s < p ∧ cb.testBit s = true then 1 else 0) + (if p + t + k ≤ s then 1 else 0) := by
  unfold dco
  by_cases hp : s < p
  · have h1 : ¬ (p + t ≤ s) := by omega
    have h2 : ¬ (p + t + k ≤ s) := by omega
    by_cases hb : cb.testBit s = true <;> simp [hp, h1, h2, hb]
  · by_cases ht : s < p + t
    · have h1 : ¬ (p + t ≤ s) := by omega
      have h2 : ¬ (p + t + k ≤ s) := by omega
      simp [hp, ht, h1, h2]
    · have h1 : p + t ≤ s := by omega
      by_cases hk : s < p + t + k
      · have h2 : ¬ (p + t + k ≤ s) := by omega
        simp [hp, ht, h1, h2, hk]
      · have h2 : p + t + k ≤ s := by omega
        simp [hp, ht, h1, h2, hk]
theorem count_id : ∀ (p t k cb : ℕ) (ss : List ℕ) (c : ℕ), c ≤ 1 →
    pinArr p t k cb ss c + immArr p t k cb ss c + cend p t k cb ss c = c + pinCar p cb ss + immCnt (p + t + k) ss
  | _, _, _, _, [], c, _ => by simp [pinArr, immArr, cend, pinCar, immCnt]
  | p, t, k, cb, s :: ss, c, hc => by
    have ih := count_id p t k cb ss (dco p t k cb s c) (dco_le _ _ _ _ _ _ hc)
    have st := count_step p t k cb s c hc
    simp only [pinArr, immArr, cend, pinCar, immCnt, List.map_cons, List.sum_cons] at ih ⊢
    omega
theorem immArr_le : ∀ (p t k cb : ℕ) (ss : List ℕ) (c : ℕ), c ≤ 1 → immArr p t k cb ss c ≤ immCnt (p + t) ss
  | _, _, _, _, [], _, _ => by simp [immArr, immCnt]
  | p, t, k, cb, s :: ss, c, hc => by
    have ih := immArr_le p t k cb ss (dco p t k cb s c) (dco_le _ _ _ _ _ _ hc)
    simp only [immArr, immCnt, List.map_cons, List.sum_cons] at ih ⊢
    split_ifs <;> omega
def pcnt : ℕ → ℕ → ℕ
  | 0, _ => 0
  | j + 1, a => pcnt j a + (if a.testBit j then 1 else 0)
theorem pcnt_or (x y : ℕ) (h : ∀ j, ¬ (x.testBit j = true ∧ y.testBit j = true)) :
    ∀ p, pcnt p (x ||| y) = pcnt p x + pcnt p y
  | 0 => rfl
  | j + 1 => by
    simp only [pcnt, pcnt_or x y h j, Nat.testBit_or]
    have := h j
    by_cases hx : x.testBit j <;> by_cases hy : y.testBit j <;> simp_all <;> omega
theorem pcnt_zero : ∀ p, pcnt p 0 = 0
  | 0 => rfl
  | j + 1 => by simp [pcnt, pcnt_zero j]
theorem pcnt_pow (s : ℕ) : ∀ p, pcnt p (2 ^ s) = if s < p then 1 else 0
  | 0 => by simp [pcnt]
  | j + 1 => by
    simp only [pcnt, pcnt_pow s j, Nat.testBit_two_pow]
    by_cases h : s < j
    · have : s ≠ j := by omega
      simp [h, this, show s < j + 1 by omega]
    · by_cases h' : s = j
      · subst h'; simp
      · have : ¬ s < j + 1 := by omega
        simp [h, this, h']
theorem pcnt_key : ∀ (p t k cb : ℕ) (ss : List ℕ) (c : ℕ), c ≤ 1 → ss.Nodup →
    pcnt p (keyOf p t k cb ss c) = pinArr p t k cb ss c
  | _, _, _, _, [], _, _, _ => by simp [keyOf, pinArr, pcnt_zero]
  | p, t, k, cb, s :: ss, c, hc, hn => by
    rcases List.nodup_cons.mp hn with ⟨hsn, hn'⟩
    have ih := pcnt_key p t k cb ss (dco p t k cb s c) (dco_le p t k cb s c hc) hn'
    simp only [keyOf, pinArr]
    rw [pcnt_or, ih]
    · congr 1
      by_cases h : s < p ∧ c = 1
      · rw [if_pos h, pcnt_pow, if_pos h.1, if_pos h.1, h.2]
      · rw [if_neg h, pcnt_zero]
        by_cases hp : s < p
        · rw [if_pos hp]; omega
        · rw [if_neg hp]
    · intro j ⟨h1, h2⟩
      split_ifs at h1 with h
      · rw [Nat.testBit_two_pow] at h1
        have : s = j := by simpa using h1
        subst this
        rw [keyOf_bit_not_mem p t k cb ss _ s hsn] at h2
        exact Bool.false_ne_true h2
      · simp at h1
theorem cend_last : ∀ (p t k cb : ℕ) (ss : List ℕ) (c s : ℕ), s < p →
    cend p t k cb (ss ++ [s]) c = if cb.testBit s then 1 else 0
  | p, t, k, cb, [], c, s, hs => by simp [cend, dco, hs]
  | p, t, k, cb, s0 :: ss, c, s, hs => by
    simp only [List.cons_append, cend]; exact cend_last p t k cb ss _ s hs
theorem outS_length : ∀ (p t k cb : ℕ) (mt : ℕ → ℕ) (l ss : List ℕ) (c : ℕ), l.length = ss.length →
    (outS p t k cb mt l ss c).length = l.length
  | _, _, _, _, _, [], [], _, _ => rfl
  | p, t, k, cb, mt, d :: ds, s :: ss, c, h => by
    simp [outS, outS_length p t k cb mt ds ss _ (by simpa using h)]
  | _, _, _, _, _, [], _ :: _, _, h => by simp at h
  | _, _, _, _, _, _ :: _, [], _, h => by simp at h
theorem word_sound (p t k cb f T : ℕ) (iv mt : ℕ → ℕ) (l ss : List ℕ)
    (hlen : l.length = 10) (hperm : ss.Perm (List.range 10))
    (hcpt : List.Forall₂ (Cpt p t k iv mt) l ss)
    (hp0 : 0 < p) (hp10 : p ≤ 10) (hlast : ∃ ss', ss = ss' ++ [0]) (hf : (if cb.testBit 0 then 1 else 0) = f)
    (hpin : PinOK p cb iv mt (keyOf p t k cb ss 0))
    (hcov : ∀ y < 10, T.testBit y = true → ∃ s < p,
      (iv s + mt s + (if (keyOf p t k cb ss 0).testBit s then 1 else 0)) % 10 = y)
    (hsurj : ∀ d < 10, ∃ s < 10, mt s = d) (hm0 : mt 0 ≠ 0) :
    let out := outS p t k cb mt l ss 0
    (∀ d < 10, d ∈ Nat.digits 10 (Nat.ofDigits 10 (ss.map mt))) ∧
    Nat.ofDigits 10 (ss.map mt) < 10 ^ 10 ∧
    Nat.ofDigits 10 l + Nat.ofDigits 10 (ss.map mt) = Nat.ofDigits 10 out + 10 ^ 10 * f ∧
    (∀ y < 10, T.testBit y = true → y ∈ out) ∧ out.length = 10 ∧ (∀ y ∈ out, y < 10) := by
  intro out
  have hnd : ss.Nodup := hperm.nodup_iff.mpr (List.nodup_range)
  have hsslen : ss.length = 10 := by simpa using hperm.length_eq
  have hss10 : ∀ s ∈ ss, s < 10 := fun s hs => List.mem_range.mp (hperm.subset hs)
  have hK : ∀ s ∈ ss, s < p → (keyOf p t k cb ss 0).testBit s = (keyOf p t k cb ss 0).testBit s :=
    fun _ _ _ => rfl
  have hch := chain p t k cb iv mt (keyOf p t k cb ss 0) l ss 0 (by norm_num) hcpt hnd hpin hK
  have hmlt : ∀ x ∈ ss.map mt, x < 10 := by
    intro x hx
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hx
    rcases List.forall₂_iff_get.mp hcpt with ⟨hl, hget⟩
    obtain ⟨i, hi⟩ := List.mem_iff_get.mp hs
    have := hget i (by have := i.2; omega) i.2
    rw [hi] at this
    exact this.2.1
  have hmem : ∀ d < 10, d ∈ ss.map mt := by
    intro d hd
    obtain ⟨s, hs, rfl⟩ := hsurj d hd
    exact List.mem_map_of_mem (hperm.symm.subset (List.mem_range.mpr hs))
  obtain ⟨ss', rfl⟩ := hlast
  have hdig : Nat.digits 10 (Nat.ofDigits 10 ((ss' ++ [0]).map mt)) = (ss' ++ [0]).map mt := by
    apply Nat.digits_ofDigits 10 (by norm_num) _ hmlt
    intro h; simp [hm0]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro d hd; rw [hdig]; exact hmem d hd
  · have := Nat.ofDigits_lt_base_pow_length (b := 10) (l := (ss' ++ [0]).map mt) (by norm_num) hmlt
    rw [List.length_map, hsslen] at this
    exact this
  · have h1 := addD_spec l ((ss' ++ [0]).map mt) 0 (by rw [List.length_map, hlen, hsslen])
    rw [hch.1, hch.2, cend_last p t k cb ss' 0 0 hp0, hf, hlen] at h1
    simpa [hsslen] using h1
  · intro y hy hT
    obtain ⟨s, hs, rfl⟩ := hcov y hy hT
    exact outS_mem p t k cb iv mt _ l (ss' ++ [0]) 0 (by norm_num) hcpt hnd (fun _ _ _ => rfl) s
      (hperm.symm.subset (List.mem_range.mpr (by omega))) hs
  · rw [outS_length p t k cb mt l _ 0 (by rw [hlen, hsslen]), hlen]
  · intro y hy
    have : ∀ (l ss : List ℕ) (c : ℕ), ∀ y ∈ outS p t k cb mt l ss c, y < 10 := by
      intro l
      induction l with
      | nil => intro ss c y hy; simp [outS] at hy
      | cons d ds ih =>
        intro ss c y hy
        cases ss with
        | nil => simp [outS] at hy
        | cons s ss =>
          simp only [outS, List.mem_cons] at hy
          rcases hy with rfl | hy
          · exact Nat.mod_lt _ (by norm_num)
          · exact ih ss _ y hy
    exact this l _ 0 y hy
def cum (c : ℕ → ℕ) (b : ℕ) : ℕ := ∑ i ∈ Finset.range b, c i
theorem cum_succ (c : ℕ → ℕ) (b : ℕ) : cum c (b + 1) = cum c b + c b := by
  simp [cum, Finset.sum_range_succ]
theorem cum_mono (c : ℕ → ℕ) {b b' : ℕ} (h : b ≤ b') : cum c b ≤ cum c b' := by
  unfold cum; exact Finset.sum_le_sum_of_subset (Finset.range_subset_range.mpr h)
theorem cum_lt_of_lt (c : ℕ → ℕ) {b b' i : ℕ} (h : b < b') (hi : i < c b) : cum c b + i < cum c b' := by
  have := cum_mono c (show b + 1 ≤ b' by omega)
  rw [cum_succ] at this; omega
theorem cum_inj (c : ℕ → ℕ) {b b' i i' : ℕ} (hi : i < c b) (hi' : i' < c b')
    (h : cum c b + i = cum c b' + i') : b = b' ∧ i = i' := by
  rcases lt_trichotomy b b' with hb | rfl | hb
  · have := cum_lt_of_lt c hb hi; omega
  · exact ⟨rfl, by omega⟩
  · have := cum_lt_of_lt c hb hi'; omega
theorem cum_bound (c : ℕ → ℕ) {b i B : ℕ} (hb : b < B) (hi : i < c b) : cum c b + i < cum c B :=
  cum_lt_of_lt c hb hi
theorem cum_surj (c : ℕ → ℕ) : ∀ (B s : ℕ), s < cum c B → ∃ b < B, ∃ i < c b, cum c b + i = s
  | 0, s, h => by simp [cum] at h
  | B + 1, s, h => by
    rw [cum_succ] at h
    by_cases hs : s < cum c B
    · obtain ⟨b, hb, i, hi, e⟩ := cum_surj c B s hs; exact ⟨b, by omega, i, hi, e⟩
    · exact ⟨B, by omega, s - cum c B, by omega, by omega⟩
def prs : List ℕ → (ℕ → ℕ) → List (ℕ × ℕ)
  | [], _ => []
  | d :: ds, cnt => (d, cnt d) :: prs ds (Function.update cnt d (cnt d + 1))
theorem prs_mem : ∀ (l : List ℕ) (cnt : ℕ → ℕ) (v j : ℕ),
    (v, j) ∈ prs l cnt ↔ cnt v ≤ j ∧ j < cnt v + l.count v
  | [], cnt, v, j => by simp [prs]
  | d :: ds, cnt, v, j => by
    rw [prs, List.mem_cons, prs_mem ds, List.count_cons]
    by_cases h : v = d
    · subst h
      simp only [Function.update_self, Prod.mk.injEq, true_and, beq_self_eq_true, if_true]
      omega
    · have h' : ¬ d = v := Ne.symm h
      simp only [Function.update_of_ne h, Prod.mk.injEq, h, false_and, false_or, beq_iff_eq, h', if_false,
        Nat.add_zero]
theorem prs_nodup : ∀ (l : List ℕ) (cnt : ℕ → ℕ), (prs l cnt).Nodup
  | [], _ => List.nodup_nil
  | d :: ds, cnt => by
    simp only [prs]
    refine List.nodup_cons.mpr ⟨?_, prs_nodup ds _⟩
    rw [prs_mem]
    simp
theorem prs_length : ∀ (l : List ℕ) (cnt : ℕ → ℕ), (prs l cnt).length = l.length
  | [], _ => rfl
  | d :: ds, cnt => by simp [prs, prs_length ds]
theorem prs_fst : ∀ (l : List ℕ) (cnt : ℕ → ℕ), (prs l cnt).map Prod.fst = l
  | [], _ => rfl
  | d :: ds, cnt => by simp [prs, prs_fst ds]
theorem prs_append : ∀ (l : List ℕ) (d : ℕ) (cnt : ℕ → ℕ),
    prs (l ++ [d]) cnt = prs l cnt ++ [(d, cnt d + l.count d)]
  | [], d, cnt => by simp [prs]
  | e :: es, d, cnt => by
    simp only [List.cons_append, prs, prs_append es d, List.count_cons]
    congr 3
    by_cases h : d = e
    · subst h; simp; omega
    · simp [Function.update_of_ne h, Ne.symm h]
def allLT (n : ℕ) (P : ℕ → Bool) : Bool := Nat.rec (motive := fun _ => Bool) true (fun i acc => acc && P i) n
theorem allLT_iff (P : ℕ → Bool) : ∀ n, allLT n P = true ↔ ∀ i < n, P i = true
  | 0 => by simp [allLT]
  | n + 1 => by
    show (allLT n P && P n) = true ↔ _
    rw [Bool.and_eq_true, allLT_iff P n]
    constructor
    · rintro ⟨h1, h2⟩ i hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | rfl
      · exact h1 i h
      · exact h2
    · intro h; exact ⟨fun i hi => h i (by omega), h n (by omega)⟩
def sumLT (n : ℕ) (g : ℕ → ℕ) : ℕ := Nat.rec (motive := fun _ => ℕ) 0 (fun i acc => acc + g i) n
theorem sumLT_eq (g : ℕ → ℕ) : ∀ n, sumLT n g = ∑ i ∈ Finset.range n, g i
  | 0 => rfl
  | n + 1 => by
    show sumLT n g + g n = _
    rw [sumLT_eq g n, Finset.sum_range_succ]
def orB (n : ℕ) (g : ℕ → ℕ) : ℕ := Nat.rec (motive := fun _ => ℕ) 0 (fun i acc => acc ||| (1 <<< g i)) n
theorem orB_bit (g : ℕ → ℕ) : ∀ n y, (orB n g).testBit y = true ↔ ∃ i < n, g i = y
  | 0, y => by simp [orB]
  | n + 1, y => by
    show (orB n g ||| (1 <<< g n)).testBit y = true ↔ _
    rw [Nat.testBit_or, Bool.or_eq_true, orB_bit g n y, Nat.one_shiftLeft, Nat.testBit_two_pow]
    constructor
    · rintro (⟨i, hi, e⟩ | h)
      · exact ⟨i, by omega, e⟩
      · exact ⟨n, by omega, by simpa using h⟩
    · rintro ⟨i, hi, e⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | rfl
      · exact Or.inl ⟨i, h, e⟩
      · exact Or.inr (by simpa using e)
def orN (n : ℕ) (g : ℕ → ℕ) : ℕ := Nat.rec (motive := fun _ => ℕ) 0 (fun i acc => acc ||| g i) n
def andN (n : ℕ) (g : ℕ → ℕ) (init : ℕ) : ℕ := Nat.rec (motive := fun _ => ℕ) init (fun i acc => acc &&& g i) n
theorem orN_bit (g : ℕ → ℕ) : ∀ n a, (orN n g).testBit a = true → ∃ i < n, (g i).testBit a = true
  | 0, a, h => by simp [orN] at h
  | n + 1, a, h => by
    change (orN n g ||| g n).testBit a = true at h
    rw [Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with h | h
    · obtain ⟨i, hi, e⟩ := orN_bit g n a h; exact ⟨i, by omega, e⟩
    · exact ⟨n, by omega, h⟩
theorem andN_bit (g : ℕ → ℕ) (init : ℕ) : ∀ n a, (andN n g init).testBit a = true →
    init.testBit a = true ∧ ∀ i < n, (g i).testBit a = true
  | 0, a, h => ⟨h, fun _ h => by omega⟩
  | n + 1, a, h => by
    change (andN n g init &&& g n).testBit a = true at h
    rw [Nat.testBit_and, Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := andN_bit g init n a h.1
    refine ⟨h1, fun i hi => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
    · exact h2 i hi
    · exact h.2
theorem foldr_or_bit (g : ℕ → ℕ) : ∀ (D : List ℕ) a, (D.foldr (fun S acc => g S ||| acc) 0).testBit a = true →
    ∃ S ∈ D, (g S).testBit a = true
  | [], a, h => by simp at h
  | S :: D, a, h => by
    simp only [List.foldr_cons, Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with h | h
    · exact ⟨S, List.mem_cons_self, h⟩
    · obtain ⟨S', hS', e⟩ := foldr_or_bit g D a h; exact ⟨S', List.mem_cons_of_mem _ hS', e⟩
def nib (x i : ℕ) : ℕ := (x >>> (4 * i)) &&& 15
theorem nib_lt (x i : ℕ) : nib x i < 16 := by
  unfold nib; exact lt_of_le_of_lt Nat.and_le_right (by norm_num)
def bv (x i : ℕ) : ℕ := if x.testBit i then 1 else 0
def ms : ℕ → ℕ → ℕ
  | 0, _ => 0
  | p + 1, s => ms p s ||| ((if s = p then (1 <<< (1 <<< p)) - 1 else ms p s) <<< (1 <<< p))
def pcntN : ℕ → ℕ → ℕ
  | 0, _ => 0
  | j + 1, a => pcntN j a + bv a j
def pcs : ℕ → ℕ → ℕ
  | 0, c => if c = 0 then 1 else 0
  | p + 1, c => pcs p c ||| ((if c = 0 then 0 else pcs p (c - 1)) <<< (1 <<< p))
def fullK (p : ℕ) : ℕ := (1 <<< (1 <<< p)) - 1
def msTab : Bool := allLT 11 (fun p => allLT p (fun s => allLT (1 <<< p) (fun a => (ms p s).testBit a == a.testBit s)))
def pcsTab : Bool := allLT 11 (fun p => allLT (p + 1) (fun c => allLT (1 <<< p) (fun a => (pcs p c).testBit a == (pcntN p a == c))))
theorem fullK_bit (p a : ℕ) (ha : a < 2 ^ p) : (fullK p).testBit a = true := by
  unfold fullK
  rw [Nat.one_shiftLeft, Nat.one_shiftLeft, Nat.testBit_two_pow_sub_one]
  simpa using ha
theorem orN_bit_of (g : ℕ → ℕ) : ∀ n a i, i < n → (g i).testBit a = true → (orN n g).testBit a = true
  | 0, _, _, h, _ => by omega
  | n + 1, a, i, hi, h => by
    change (orN n g ||| g n).testBit a = true
    rw [Nat.testBit_or, Bool.or_eq_true]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
    · exact Or.inl (orN_bit_of g n a i hi h)
    · exact Or.inr h
structure Blk where
  l : ℕ
  f : ℕ
  R : ℕ
  p : ℕ
  t : ℕ
  k : ℕ
  cb : ℕ
  iv : ℕ
  tv : ℕ
  th : ℕ
  q : ℕ
  tm : ℕ
  Ts : List ℕ
  D : List ℕ
def bpInv (l b : ℕ) : ℕ := if b = 0 then l else if b ≤ l then b - 1 else b
def bp (l v : ℕ) : ℕ := if v = l then 0 else if v < l then v + 1 else v
theorem bpInv_bp (l v : ℕ) : bpInv l (bp l v) = v := by
  unfold bp bpInv
  by_cases h1 : v = l
  · simp [h1]
  · by_cases h2 : v < l
    · simp only [h1, h2, if_false, if_true]
      have : ¬ (v + 1 = 0) := by omega
      have h3 : v + 1 ≤ l := by omega
      simp [this, h3]
    · simp only [h1, h2, if_false]
      have : ¬ (v = 0) := by omega
      have h3 : ¬ v ≤ l := by omega
      simp [this, h3]
theorem bp_lt (l v : ℕ) (hl : l < 10) (hv : v < 10) : bp l v < 10 := by
  unfold bp; split_ifs <;> omega
def cP (B : Blk) (b : ℕ) : ℕ := if B.R.testBit (bpInv B.l b) then 1 + nib B.q (bpInv B.l b) else 0
def cT (B : Blk) (v : ℕ) : ℕ := bv B.tm v
def pinLay (B : Blk) : Bool :=
  allLT 10 (fun b => allLT (cP B b) (fun i => Nat.beq (nib B.iv (sumLT b (cP B) + i)) (bpInv B.l b))) &&
  Nat.beq (sumLT 10 (cP B)) B.p
def trLay (B : Blk) : Bool :=
  allLT 10 (fun v => !B.tm.testBit v || Nat.beq (nib B.tv (sumLT v (cT B))) v) &&
  Nat.beq (sumLT 10 (cT B)) B.t &&
  allLT 10 (fun v => !B.tm.testBit v || B.R.testBit v)
def bt (x i : ℕ) : ℕ := (x >>> i) &&& 1
def descL (L : ℕ) : ℕ := Nat.rec (motive := fun _ => ℕ) 0 (fun x acc => if bt L x = 1 then (acc <<< 4) ||| x else acc) 10
def trM (B : Blk) : ℕ := Nat.rec (motive := fun _ => ℕ) 0 (fun j acc => acc ||| ((9 - nib B.tv j) <<< (4 * j))) B.t
def resvM (B : Blk) : ℕ := orB B.t (fun j => 9 - nib B.tv j)
def mv (B : Blk) (S : ℕ) : ℕ :=
  let used := orB B.p (fun s => nib S s) ||| resvM B
  let d := descL (1023 - used)
  let n := 10 - B.p - B.t
  let imm := (d >>> (4 * (n - B.k))) ||| ((d &&& ((1 <<< (4 * (n - B.k))) - 1)) <<< (4 * B.k))
  S ||| (trM B <<< (4 * B.p)) ||| (imm <<< (4 * (B.p + B.t)))
def sChkV (B : Blk) (S m : ℕ) : Bool :=
  Nat.beq (orB 10 (fun s => nib m s)) 1023 && !Nat.beq (nib m 0) 0 &&
  allLT B.p (fun s => Nat.beq (nib m s) (nib S s)) &&
  allLT B.t (fun j => Nat.beq (nib m (B.p + j) + nib B.tv j) 9) &&
  allLT (10 - B.p - B.t) (fun r => if r < B.k then Nat.ble (nib B.th r + nib m (B.p + B.t + r)) 8
    else Nat.ble 10 (nib B.th r + nib m (B.p + B.t + r)))
def sChk (B : Blk) (S : ℕ) : Bool := sChkV B S (mv B S)
def consK (B : Blk) (S s : ℕ) : ℕ :=
  let x := nib B.iv s + nib S s
  let c := bv B.cb s
  let M := ms B.p s
  (if Nat.beq (x / 10) c then fullK B.p ^^^ M else 0) ||| (if Nat.beq ((x + 1) / 10) c then M else 0)
def outK (B : Blk) (S s y : ℕ) : ℕ :=
  let x := nib B.iv s + nib S s
  let M := ms B.p s
  (if Nat.beq (x % 10) y then fullK B.p ^^^ M else 0) ||| (if Nat.beq ((x + 1) % 10) y then M else 0)
def updY : List ℕ → ℕ → ℕ → List ℕ
  | [], _, _ => []
  | a :: as, 0, m => (a ||| m) :: as
  | a :: as, n + 1, m => a :: updY as n m
def ysN (B : Blk) (S : ℕ) (n : ℕ) : List ℕ :=
  Nat.rec (motive := fun _ => List ℕ) (List.replicate 10 0)
    (fun s Y => updY (updY Y ((nib B.iv s + nib S s) % 10) (fullK B.p ^^^ ms B.p s))
      ((nib B.iv s + nib S s + 1) % 10) (ms B.p s)) n
def validK (B : Blk) (S T : ℕ) : ℕ :=
  andN B.p (fun s => consK B S s) (fullK B.p) &&&
  andN 10 (fun y => if T.testBit y then (ysN B S B.p).getD y 0 else fullK B.p) (fullK B.p)
def ncB (B : Blk) : ℕ := sumLT B.p (fun s => bv B.cb s)
def hiB (B : Blk) : ℕ := ncB B + (10 - B.p - B.t - B.k) - B.f
def loB (B : Blk) : ℕ := hiB B - (10 - B.p - B.t)
def boxK (B : Blk) : ℕ := orN (hiB B + 1 - loB B) (fun i => pcs B.p (loB B + i))
def keyChk (B : Blk) : Bool :=
  B.Ts.all (fun T => Nat.beq (boxK B &&& B.D.foldr (fun S acc => validK B S T ||| acc) 0) (boxK B))
def bChk (B : Blk) : Bool :=
  Nat.ble 1 B.p && Nat.ble (B.p + B.t + B.k) 10 && Nat.ble B.p 10 && Nat.beq (bv B.cb 0) B.f &&
  Nat.blt B.l 10 && B.R.testBit B.l && Nat.blt B.f 2 &&
  pinLay B && trLay B && B.D.all (sChk B) && keyChk B
def eC (B : Blk) (H v : ℕ) : ℕ := if B.R.testBit v then nib H v - 1 - nib B.q v - bv B.tm v else 0
def cellOK (B : Blk) (H : ℕ) : Bool :=
  allLT 10 (fun v => (B.R.testBit v == !Nat.beq (nib H v) 0) &&
    (!B.R.testBit v || Nat.ble (1 + nib B.q v + bv B.tm v) (nib H v))) &&
  Nat.beq (sumLT 10 (eC B H)) (10 - B.p - B.t) &&
  allLT 10 (fun v => allLT (eC B H v) (fun i =>
    if sumLT v (eC B H) + i < B.k then Nat.ble v (nib B.th (sumLT v (eC B H) + i))
    else Nat.ble (nib B.th (sumLT v (eC B H) + i)) v))
def bc (B : Blk) (H b : ℕ) : ℕ :=
  if b < 10 then cP B b else if b < 20 then cT B (b - 10) else if b < 30 then eC B H (b - 20) else 0
def bkt (B : Blk) (H v j : ℕ) : ℕ × ℕ :=
  if nib H v - 1 - j ≤ nib B.q v then (bp B.l v, nib H v - 1 - j)
  else if bv B.tm v = 1 ∧ j = 0 then (10 + v, 0)
  else (20 + v, j - bv B.tm v)
def slot (B : Blk) (H v j : ℕ) : ℕ := cum (bc B H) (bkt B H v j).1 + (bkt B H v j).2
theorem cum_add (c : ℕ → ℕ) (a : ℕ) : ∀ n, cum c (a + n) = cum c a + sumLT n (fun i => c (a + i))
  | 0 => by simp [sumLT]
  | n + 1 => by
    rw [show a + (n + 1) = (a + n) + 1 by omega, cum_succ, cum_add c a n]
    show _ = cum c a + (sumLT n (fun i => c (a + i)) + c (a + n))
    ring
theorem sumLT_congr (f g : ℕ → ℕ) : ∀ n, (∀ i < n, f i = g i) → sumLT n f = sumLT n g
  | 0, _ => rfl
  | n + 1, h => by
    show sumLT n f + f n = sumLT n g + g n
    rw [sumLT_congr f g n (fun i hi => h i (by omega)), h n (by omega)]
theorem cum_eq_sumLT (c : ℕ → ℕ) (n : ℕ) : cum c n = sumLT n c := by
  rw [sumLT_eq]; rfl
theorem bc_cum10 (B : Blk) (H : ℕ) : ∀ b ≤ 10, cum (bc B H) b = sumLT b (cP B) := by
  intro b hb
  rw [cum_eq_sumLT]
  apply sumLT_congr
  intro i hi; simp [bc, show i < 10 by omega]
theorem bc_cum20 (B : Blk) (H : ℕ) (v : ℕ) (hv : v ≤ 10) :
    cum (bc B H) (10 + v) = sumLT 10 (cP B) + sumLT v (cT B) := by
  rw [cum_add, bc_cum10 B H 10 le_rfl]
  congr 1
  apply sumLT_congr
  intro i hi; simp [bc, show ¬ (10 + i < 10) by omega, show 10 + i < 20 by omega]
theorem bc_cum30 (B : Blk) (H : ℕ) (v : ℕ) (hv : v ≤ 10) :
    cum (bc B H) (20 + v) = sumLT 10 (cP B) + sumLT 10 (cT B) + sumLT v (eC B H) := by
  rw [cum_add, show (20 : ℕ) = 10 + 10 by rfl, bc_cum20 B H 10 le_rfl]
  congr 1
  apply sumLT_congr
  intro i hi; simp [bc, show ¬ (10 + 10 + i < 10) by omega, show ¬ (10 + 10 + i < 20) by omega,
    show 10 + 10 + i < 30 by omega]
theorem cellOK_spec (B : Blk) (H : ℕ) (h : cellOK B H = true) :
    (∀ v < 10, (B.R.testBit v = true ↔ nib H v ≠ 0)) ∧
    (∀ v < 10, B.R.testBit v = true → 1 + nib B.q v + bv B.tm v ≤ nib H v) ∧
    sumLT 10 (eC B H) = 10 - B.p - B.t ∧
    (∀ v < 10, ∀ i < eC B H v,
      (sumLT v (eC B H) + i < B.k → v ≤ nib B.th (sumLT v (eC B H) + i)) ∧
      (¬ (sumLT v (eC B H) + i < B.k) → nib B.th (sumLT v (eC B H) + i) ≤ v)) := by
  unfold cellOK at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  rw [allLT_iff] at h1 h3
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro v hv
    have := (h1 v hv)
    simp only [Bool.and_eq_true, beq_iff_eq] at this
    rw [this.1, Bool.not_eq_true', Bool.eq_false_iff, Ne, Nat.beq_eq]
  · intro v hv hR
    have := (h1 v hv)
    simp only [Bool.and_eq_true, Bool.or_eq_true, hR, Bool.not_true, Bool.false_eq_true, false_or] at this
    exact Nat.le_of_ble_eq_true this.2
  · exact Nat.eq_of_beq_eq_true h2
  · intro v hv i hi
    have := (allLT_iff _ _).mp (h3 v hv) i hi
    constructor
    · intro hk; rw [if_pos hk] at this; exact Nat.le_of_ble_eq_true this
    · intro hk; rw [if_neg hk] at this; exact Nat.le_of_ble_eq_true this
structure BFacts (B : Blk) : Prop where
  p1 : 1 ≤ B.p
  ptk : B.p + B.t + B.k ≤ 10
  f0 : bv B.cb 0 = B.f
  l10 : B.l < 10
  lR : B.R.testBit B.l = true
  f2 : B.f < 2
  pin : ∀ b < 10, ∀ i < cP B b, nib B.iv (sumLT b (cP B) + i) = bpInv B.l b
  pinS : sumLT 10 (cP B) = B.p
  tr : ∀ v < 10, B.tm.testBit v = true → nib B.tv (sumLT v (cT B)) = v
  trS : sumLT 10 (cT B) = B.t
  trR : ∀ v < 10, B.tm.testBit v = true → B.R.testBit v = true
  sD : ∀ S ∈ B.D, sChk B S = true
  key : ∀ T ∈ B.Ts, (boxK B &&& B.D.foldr (fun S acc => validK B S T ||| acc) 0) = boxK B
theorem bChk_spec (B : Blk) (h : bChk B = true) : BFacts B := by
  unfold bChk at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩ := h
  unfold pinLay at h8; unfold trLay at h9; unfold keyChk at h11
  simp only [Bool.and_eq_true] at h8 h9
  rw [List.all_eq_true] at h10 h11
  rw [allLT_iff] at h8 h9
  refine ⟨Nat.le_of_ble_eq_true h1, Nat.le_of_ble_eq_true h2, Nat.eq_of_beq_eq_true h4,
    (Nat.le_of_ble_eq_true h5 : B.l + 1 ≤ 10), h6, (Nat.le_of_ble_eq_true h7 : B.f + 1 ≤ 2), ?_, Nat.eq_of_beq_eq_true h8.2, ?_,
    Nat.eq_of_beq_eq_true h9.1.2, ?_, h10, ?_⟩
  · intro b hb i hi
    exact Nat.eq_of_beq_eq_true ((allLT_iff _ _).mp (h8.1 b hb) i hi)
  · intro v hv htm
    have := h9.1.1 v hv
    simp only [htm, Bool.not_true, Bool.false_or] at this
    exact Nat.eq_of_beq_eq_true this
  · intro v hv htm
    have := (allLT_iff _ _).mp h9.2 v hv
    simpa [htm] using this
  · intro T hT
    exact Nat.eq_of_beq_eq_true (h11 T hT)
structure CFacts (B : Blk) (H : ℕ) : Prop where
  supp : ∀ v < 10, (B.R.testBit v = true ↔ nib H v ≠ 0)
  room : ∀ v < 10, B.R.testBit v = true → 1 + nib B.q v + bv B.tm v ≤ nib H v
  esum : sumLT 10 (eC B H) = 10 - B.p - B.t
  thr : ∀ v < 10, ∀ i < eC B H v,
      (sumLT v (eC B H) + i < B.k → v ≤ nib B.th (sumLT v (eC B H) + i)) ∧
      (¬ (sumLT v (eC B H) + i < B.k) → nib B.th (sumLT v (eC B H) + i) ≤ v)
theorem cellOK_facts (B : Blk) (H : ℕ) (h : cellOK B H = true) : CFacts B H := by
  obtain ⟨a, b, c, d⟩ := cellOK_spec B H h; exact ⟨a, b, c, d⟩
theorem bv_le (x i : ℕ) : bv x i ≤ 1 := by unfold bv; split_ifs <;> omega
theorem bv_eq_one (x i : ℕ) : bv x i = 1 ↔ x.testBit i = true := by unfold bv; split_ifs with h <;> simp [h]
variable {B : Blk} {H : ℕ}
theorem bucket_ok (F : BFacts B) (C : CFacts B H) {v j : ℕ} (hv : v < 10) (hj : j < nib H v) :
    (bkt B H v j).1 < 30 ∧ (bkt B H v j).2 < bc B H (bkt B H v j).1 := by
  have hR : B.R.testBit v = true := (C.supp v hv).mpr (by omega)
  have hroom := C.room v hv hR
  unfold bkt
  by_cases h1 : nib H v - 1 - j ≤ nib B.q v
  · rw [if_pos h1]
    have hb := bp_lt B.l v F.l10 hv
    refine ⟨by omega, ?_⟩
    simp only [bc, hb, if_true, cP, bpInv_bp, hR]
    omega
  · rw [if_neg h1]
    by_cases h2 : bv B.tm v = 1 ∧ j = 0
    · rw [if_pos h2]
      refine ⟨by omega, ?_⟩
      simp only [bc, show ¬ (10 + v < 10) by omega, show 10 + v < 20 by omega, if_true, if_false, cT,
        show 10 + v - 10 = v by omega, h2.1]
      omega
    · rw [if_neg h2]
      refine ⟨by omega, ?_⟩
      simp only [bc, show ¬ (20 + v < 10) by omega, show ¬ (20 + v < 20) by omega, show 20 + v < 30 by omega,
        if_true, if_false, eC, show 20 + v - 20 = v by omega, hR]
      have := bv_le B.tm v
      by_cases ht : bv B.tm v = 1
      · have : j ≠ 0 := fun h => h2 ⟨ht, h⟩
        omega
      · have : bv B.tm v = 0 := by omega
        omega
theorem cum30 (F : BFacts B) (C : CFacts B H) : cum (bc B H) 30 = 10 := by
  have := bc_cum30 B H 10 le_rfl
  rw [show (20 : ℕ) + 10 = 30 by rfl] at this
  rw [this, F.pinS, F.trS, C.esum]
  have := F.ptk
  omega
theorem slot_lt (F : BFacts B) (C : CFacts B H) {v j : ℕ} (hv : v < 10) (hj : j < nib H v) :
    slot B H v j < 10 := by
  obtain ⟨h1, h2⟩ := bucket_ok F C hv hj
  have := cum_bound (bc B H) h1 h2
  rw [cum30 F C] at this
  exact this
theorem slot_inj (F : BFacts B) (C : CFacts B H) {v j v' j' : ℕ} (hv : v < 10) (hj : j < nib H v)
    (hv' : v' < 10) (hj' : j' < nib H v') (h : slot B H v j = slot B H v' j') : v = v' ∧ j = j' := by
  obtain ⟨_, h2⟩ := bucket_ok F C hv hj
  obtain ⟨_, h2'⟩ := bucket_ok F C hv' hj'
  obtain ⟨eb, ei⟩ := cum_inj (bc B H) h2 h2' h
  have hb := bp_lt B.l v F.l10 hv
  have hb' := bp_lt B.l v' F.l10 hv'
  unfold bkt at eb ei
  by_cases a1 : nib H v - 1 - j ≤ nib B.q v <;> by_cases a1' : nib H v' - 1 - j' ≤ nib B.q v'
  · rw [if_pos a1, if_pos a1'] at eb ei
    simp only at eb ei
    have : v = v' := by rw [← bpInv_bp B.l v, ← bpInv_bp B.l v', eb]
    subst this; exact ⟨rfl, by omega⟩
  · rw [if_pos a1, if_neg a1'] at eb
    exfalso
    by_cases a2' : bv B.tm v' = 1 ∧ j' = 0
    · rw [if_pos a2'] at eb; simp only at eb; omega
    · rw [if_neg a2'] at eb; simp only at eb; omega
  · rw [if_neg a1, if_pos a1'] at eb
    exfalso
    by_cases a2 : bv B.tm v = 1 ∧ j = 0
    · rw [if_pos a2] at eb; simp only at eb; omega
    · rw [if_neg a2] at eb; simp only at eb; omega
  · rw [if_neg a1, if_neg a1'] at eb ei
    by_cases a2 : bv B.tm v = 1 ∧ j = 0 <;> by_cases a2' : bv B.tm v' = 1 ∧ j' = 0
    · rw [if_pos a2, if_pos a2'] at eb; simp only at eb; exact ⟨by omega, by omega⟩
    · rw [if_pos a2, if_neg a2'] at eb; simp only at eb; omega
    · rw [if_neg a2, if_pos a2'] at eb; simp only at eb; omega
    · rw [if_neg a2, if_neg a2'] at eb ei
      simp only at eb ei
      have : v = v' := by omega
      subst this
      have := bv_le B.tm v
      by_cases ht : bv B.tm v = 1
      · have : j ≠ 0 := fun h => a2 ⟨ht, h⟩
        have : j' ≠ 0 := fun h => a2' ⟨ht, h⟩
        exact ⟨rfl, by omega⟩
      · exact ⟨rfl, by omega⟩
variable {B : Blk} {H : ℕ}
theorem sumLT_lt (c : ℕ → ℕ) {v n : ℕ} (hv : v < n) (hc : 0 < c v) : sumLT v c < sumLT n c := by
  rw [← cum_eq_sumLT, ← cum_eq_sumLT]
  have := cum_lt_of_lt c hv hc
  omega
theorem slot_class (F : BFacts B) (C : CFacts B H) {v j : ℕ} (hv : v < 10) (hj : j < nib H v) :
    (slot B H v j < B.p → nib B.iv (slot B H v j) = v) ∧
    (B.p ≤ slot B H v j → slot B H v j < B.p + B.t → nib B.tv (slot B H v j - B.p) = v) ∧
    (B.p + B.t ≤ slot B H v j →
      (slot B H v j - B.p - B.t < B.k → v ≤ nib B.th (slot B H v j - B.p - B.t)) ∧
      (¬ (slot B H v j - B.p - B.t < B.k) → nib B.th (slot B H v j - B.p - B.t) ≤ v)) := by
  have hR : B.R.testBit v = true := (C.supp v hv).mpr (by omega)
  obtain ⟨hb30, hidx⟩ := bucket_ok F C hv hj
  have hp := F.pinS
  have ht := F.trS
  unfold slot at *
  unfold bkt at *
  by_cases a1 : nib H v - 1 - j ≤ nib B.q v
  · rw [if_pos a1] at *
    simp only at *
    have hb := bp_lt B.l v F.l10 hv
    have e1 : cum (bc B H) (bp B.l v) = sumLT (bp B.l v) (cP B) := bc_cum10 B H _ (by omega)
    have hlt : cum (bc B H) (bp B.l v) + (nib H v - 1 - j) < B.p := by
      have := cum_lt_of_lt (bc B H) hb hidx
      rw [bc_cum10 B H 10 le_rfl, hp] at this; exact this
    have hc : nib H v - 1 - j < cP B (bp B.l v) := by simpa [bc, hb] using hidx
    refine ⟨fun _ => ?_, fun h1 _ => by omega, fun h1 => by omega⟩
    rw [e1, F.pin _ hb _ hc, bpInv_bp]
  · rw [if_neg a1] at *
    by_cases a2 : bv B.tm v = 1 ∧ j = 0
    · rw [if_pos a2] at *
      simp only at *
      have e2 : cum (bc B H) (10 + v) = sumLT 10 (cP B) + sumLT v (cT B) := bc_cum20 B H v (by omega)
      have hct : 0 < cT B v := by simp [cT, a2.1]
      have hlt := sumLT_lt (cT B) hv hct
      have htm : B.tm.testBit v = true := (bv_eq_one _ _).mp a2.1
      refine ⟨fun h => by omega, fun _ _ => ?_, fun h => by omega⟩
      rw [e2, hp, show B.p + sumLT v (cT B) + 0 - B.p = sumLT v (cT B) by omega]
      exact F.tr v hv htm
    · rw [if_neg a2] at *
      simp only at *
      have e3 : cum (bc B H) (20 + v) = sumLT 10 (cP B) + sumLT 10 (cT B) + sumLT v (eC B H) := bc_cum30 B H v (by omega)
      have hi : j - bv B.tm v < eC B H v := by
        simpa [bc, show ¬ (20 + v < 10) by omega, show ¬ (20 + v < 20) by omega, show 20 + v < 30 by omega] using hidx
      rw [e3, hp, ht]
      refine ⟨fun h => by omega, fun h _ => by omega, fun _ => ?_⟩
      rw [show B.p + B.t + sumLT v (eC B H) + (j - bv B.tm v) - B.p - B.t = sumLT v (eC B H) + (j - bv B.tm v) by omega]
      exact C.thr v hv _ hi
structure SFacts (B : Blk) (S m : ℕ) : Prop where
  surj : ∀ y < 10, ∃ s < 10, nib m s = y
  lt : ∀ s < 10, nib m s < 10
  lead : nib m 0 ≠ 0
  pin : ∀ s < B.p, nib m s = nib S s
  tr : ∀ j < B.t, nib m (B.p + j) + nib B.tv j = 9
  imm : ∀ r < 10 - B.p - B.t, (r < B.k → nib B.th r + nib m (B.p + B.t + r) ≤ 8) ∧
    (¬ r < B.k → 10 ≤ nib B.th r + nib m (B.p + B.t + r))
theorem sChkV_facts (S m : ℕ) (h : sChkV B S m = true) : SFacts B S m := by
  unfold sChkV at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  have h1' := Nat.eq_of_beq_eq_true h1
  rw [allLT_iff] at h3 h4 h5
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro y hy
    have : (orB 10 (fun s => nib m s)).testBit y = true := by rw [h1']; interval_cases y <;> decide
    obtain ⟨s, hs, e⟩ := (orB_bit _ 10 y).mp this
    exact ⟨s, hs, e⟩
  · intro s hs
    have : (orB 10 (fun s => nib m s)).testBit (nib m s) = true := (orB_bit _ 10 _).mpr ⟨s, hs, rfl⟩
    rw [h1'] at this
    by_contra hc
    have : (1023 : ℕ).testBit (nib m s) = false := by
      apply Nat.testBit_eq_false_of_lt
      calc (1023 : ℕ) < 2 ^ 10 := by norm_num
        _ ≤ 2 ^ nib m s := Nat.pow_le_pow_right (by norm_num) (by omega)
    simp_all
  · intro h0; rw [h0] at h2; simp at h2
  · intro s hs; exact Nat.eq_of_beq_eq_true (h3 s hs)
  · intro j hj; exact Nat.eq_of_beq_eq_true (h4 j hj)
  · intro r hr
    have := h5 r hr
    constructor
    · intro hk; rw [if_pos hk] at this; exact Nat.le_of_ble_eq_true this
    · intro hk; rw [if_neg hk] at this; exact Nat.le_of_ble_eq_true this
theorem msTab_spec (h : msTab = true) : ∀ p ≤ 10, ∀ s < p, ∀ a < 2 ^ p, (ms p s).testBit a = a.testBit s := by
  intro p hp s hs a ha
  unfold msTab at h
  have := (allLT_iff _ _).mp ((allLT_iff _ _).mp ((allLT_iff _ _).mp h p (by omega)) s hs) a
    (by rw [Nat.one_shiftLeft]; exact ha)
  simpa using this
theorem pcsTab_spec (h : pcsTab = true) : ∀ p ≤ 10, ∀ c ≤ p, ∀ a < 2 ^ p,
    (pcs p c).testBit a = true ↔ pcntN p a = c := by
  intro p hp c hc a ha
  unfold pcsTab at h
  have := (allLT_iff _ _).mp ((allLT_iff _ _).mp ((allLT_iff _ _).mp h p (by omega)) c (by omega)) a
    (by rw [Nat.one_shiftLeft]; exact ha)
  simp only [beq_iff_eq] at this
  rw [this]; simp
theorem bv_testBit (a s : ℕ) : a.testBit s = true ↔ bv a s = 1 := (bv_eq_one a s).symm
variable {B : Blk}
theorem consK_spec (hms : msTab = true) (hp : B.p ≤ 10) {S s a : ℕ} (hs : s < B.p) (ha : a < 2 ^ B.p)
    (h : (consK B S s).testBit a = true) :
    (nib B.iv s + nib S s + bv a s) / 10 = bv B.cb s := by
  have hM := msTab_spec hms B.p hp s hs a ha
  have hF := fullK_bit B.p a ha
  unfold consK at h
  simp only [Nat.testBit_or, Bool.or_eq_true] at h
  by_cases hb : a.testBit s = true
  · have hbv : bv a s = 1 := by simp [bv, hb]
    rw [hbv]
    rcases h with h | h
    · split_ifs at h
      · rw [Nat.testBit_xor, hF, hM, hb] at h; simp at h
      · simp at h
    · split_ifs at h with h1
      · exact Nat.eq_of_beq_eq_true h1
      · simp at h
  · have hbv : bv a s = 0 := by simp [bv, hb]
    rw [hbv, Nat.add_zero]
    rcases h with h | h
    · split_ifs at h with h1
      · exact Nat.eq_of_beq_eq_true h1
      · simp at h
    · split_ifs at h
      · rw [hM] at h; exact absurd h hb
      · simp at h
theorem outK_spec (hms : msTab = true) (hp : B.p ≤ 10) {S s y a : ℕ} (hs : s < B.p) (ha : a < 2 ^ B.p)
    (h : (outK B S s y).testBit a = true) :
    (nib B.iv s + nib S s + bv a s) % 10 = y := by
  have hM := msTab_spec hms B.p hp s hs a ha
  have hF := fullK_bit B.p a ha
  unfold outK at h
  simp only [Nat.testBit_or, Bool.or_eq_true] at h
  by_cases hb : a.testBit s = true
  · have hbv : bv a s = 1 := by simp [bv, hb]
    rw [hbv]
    rcases h with h | h
    · split_ifs at h
      · rw [Nat.testBit_xor, hF, hM, hb] at h; simp at h
      · simp at h
    · split_ifs at h with h1
      · exact Nat.eq_of_beq_eq_true h1
      · simp at h
  · have hbv : bv a s = 0 := by simp [bv, hb]
    rw [hbv, Nat.add_zero]
    rcases h with h | h
    · split_ifs at h with h1
      · exact Nat.eq_of_beq_eq_true h1
      · simp at h
    · split_ifs at h
      · rw [hM] at h; exact absurd h hb
      · simp at h
theorem updY_bit : ∀ (Y : List ℕ) (i m y a : ℕ), ((updY Y i m).getD y 0).testBit a = true →
    (Y.getD y 0).testBit a = true ∨ (y = i ∧ m.testBit a = true)
  | [], i, m, y, a, h => by simp [updY] at h
  | b :: Y, 0, m, y, a, h => by
    cases y with
    | zero =>
      simp only [updY, List.getD_cons_zero, Nat.testBit_or, Bool.or_eq_true] at h ⊢
      rcases h with h | h
      · exact Or.inl h
      · exact Or.inr ⟨trivial, h⟩
    | succ y => left; simpa [updY] using h
  | b :: Y, i + 1, m, y, a, h => by
    cases y with
    | zero => left; simpa [updY] using h
    | succ y =>
      simp only [updY, List.getD_cons_succ] at h ⊢
      rcases updY_bit Y i m y a h with h' | ⟨h1, h2⟩
      · exact Or.inl h'
      · exact Or.inr ⟨by omega, h2⟩
theorem ysN_spec (hms : msTab = true) (hp : B.p ≤ 10) {S a : ℕ} (ha : a < 2 ^ B.p) :
    ∀ n, n ≤ B.p → ∀ y, ((ysN B S n).getD y 0).testBit a = true →
      ∃ s < n, (nib B.iv s + nib S s + bv a s) % 10 = y
  | 0, _, y, h => by
    exfalso
    change ((List.replicate 10 0).getD y 0).testBit a = true at h
    rw [List.getD_eq_getElem?_getD, List.getElem?_replicate] at h
    split_ifs at h <;> simp at h
  | n + 1, hn, y, h => by
    change ((updY (updY (ysN B S n) ((nib B.iv n + nib S n) % 10) (fullK B.p ^^^ ms B.p n))
      ((nib B.iv n + nib S n + 1) % 10) (ms B.p n)).getD y 0).testBit a = true at h
    have hM := msTab_spec hms B.p hp n (by omega) a ha
    rcases updY_bit _ _ _ _ _ h with h | ⟨hy, hm⟩
    · rcases updY_bit _ _ _ _ _ h with h | ⟨hy, hm⟩
      · obtain ⟨s, hs, e⟩ := ysN_spec hms hp ha n (by omega) y h
        exact ⟨s, by omega, e⟩
      · rw [Nat.testBit_xor, fullK_bit _ _ ha, hM] at hm
        have hb : a.testBit n = false := by simpa using hm
        refine ⟨n, by omega, ?_⟩
        rw [show bv a n = 0 by simp [bv, hb]]; omega
    · rw [hM] at hm
      refine ⟨n, by omega, ?_⟩
      rw [show bv a n = 1 by simp [bv, hm]]; omega
theorem validK_spec (hms : msTab = true) (hp : B.p ≤ 10) {S T a : ℕ} (ha : a < 2 ^ B.p)
    (h : (validK B S T).testBit a = true) :
    (∀ s < B.p, (nib B.iv s + nib S s + bv a s) / 10 = bv B.cb s) ∧
    (∀ y < 10, T.testBit y = true → ∃ s < B.p, (nib B.iv s + nib S s + bv a s) % 10 = y) := by
  unfold validK at h
  rw [Nat.testBit_and, Bool.and_eq_true] at h
  obtain ⟨_, h1⟩ := andN_bit _ _ _ _ h.1
  obtain ⟨_, h2⟩ := andN_bit _ _ _ _ h.2
  refine ⟨fun s hs => consK_spec hms hp hs ha (h1 s hs), fun y hy hT => ?_⟩
  have := h2 y hy
  rw [if_pos hT] at this
  exact ysN_spec hms hp ha B.p le_rfl y this
theorem keyOf_lt : ∀ (p t k cb : ℕ) (ss : List ℕ) (c : ℕ), keyOf p t k cb ss c < 2 ^ p
  | p, _, _, _, [], _ => by simp [keyOf]
  | p, t, k, cb, s :: ss, c => by
    simp only [keyOf]
    apply Nat.or_lt_two_pow
    · split_ifs with h
      · exact Nat.pow_lt_pow_right (by norm_num) h.1
      · positivity
    · exact keyOf_lt p t k cb ss _
theorem pcnt_eq_pcntN : ∀ p a, pcnt p a = pcntN p a
  | 0, _ => rfl
  | j + 1, a => by simp [pcnt, pcntN, pcnt_eq_pcntN j a, bv]
theorem pcntN_le : ∀ p a, pcntN p a ≤ p
  | 0, _ => le_rfl
  | j + 1, a => by have := pcntN_le j a; have := bv_le a j; simp only [pcntN]; omega
theorem sum_range_map (g : ℕ → ℕ) : ∀ n, ((List.range n).map g).sum = sumLT n g
  | 0 => rfl
  | n + 1 => by
    rw [List.range_succ, List.map_append, List.sum_append, sum_range_map g n]
    simp [sumLT]
theorem sumLT_trunc (g : ℕ → ℕ) (p : ℕ) (hg : ∀ i, p ≤ i → g i = 0) : ∀ n, p ≤ n → sumLT n g = sumLT p g
  | 0, h => by rw [show p = 0 by omega]
  | n + 1, h => by
    by_cases h' : p ≤ n
    · show sumLT n g + g n = _
      rw [sumLT_trunc g p hg n h', hg n h']; rfl
    · rw [show p = n + 1 by omega]
theorem sumLT_ge (lo : ℕ) : ∀ n, sumLT n (fun s => if lo ≤ s then 1 else 0) = n - lo
  | 0 => by simp [sumLT]
  | n + 1 => by
    show sumLT n _ + _ = _
    rw [sumLT_ge lo n]; dsimp only; split_ifs <;> omega
theorem perm_sum {ss : List ℕ} (h : ss.Perm (List.range 10)) (g : ℕ → ℕ) : (ss.map g).sum = sumLT 10 g := by
  rw [(h.map g).sum_eq, sum_range_map]
variable {B : Blk} {H : ℕ}
theorem word_main (B : Blk) (H : ℕ) (l : List ℕ) (T : ℕ)
    (hb : bChk B = true) (hc : cellOK B H = true) (hT : ∃ T' ∈ B.Ts, T &&& T' = T)
    (hms : msTab = true) (hpcs : pcsTab = true)
    (hlen : l.length = 10) (hdig : ∀ d ∈ l, d < 10)
    (hH : ∀ v < 10, l.count v = nib H v)
    (hlast : ∃ l', l = l' ++ [B.l]) :
    ∃ M : ℕ, ∃ out : List ℕ, (∀ d < 10, d ∈ Nat.digits 10 M) ∧ M < 10 ^ 10 ∧
      Nat.ofDigits 10 l + M = Nat.ofDigits 10 out + 10 ^ 10 * B.f ∧
      (∀ y < 10, T.testBit y = true → y ∈ out) ∧ out.length = 10 ∧ (∀ y ∈ out, y < 10) := by
  have F := bChk_spec B hb
  have C := cellOK_facts B H hc
  have hp10 : B.p ≤ 10 := by have := F.ptk; omega
  set pr := prs l (fun _ => 0) with hpr
  have hval : ∀ x ∈ pr, x.1 < 10 ∧ x.2 < nib H x.1 := by
    intro x hx
    have h1 : x.1 ∈ l := by
      rw [← prs_fst l (fun _ => 0)]; exact List.mem_map_of_mem hx
    have h2 := (prs_mem l (fun _ => 0) x.1 x.2).mp (by simpa using hx)
    have h3 := hdig _ h1
    refine ⟨h3, ?_⟩
    rw [← hH _ h3]; simpa using h2.2
  set ss := pr.map (fun x => slot B H x.1 x.2) with hss
  have hnd : ss.Nodup := by
    apply List.Nodup.map_on _ (prs_nodup l _)
    intro x hx y hy e
    obtain ⟨a1, a2⟩ := hval x hx
    obtain ⟨b1, b2⟩ := hval y hy
    obtain ⟨e1, e2⟩ := slot_inj F C a1 a2 b1 b2 e
    exact Prod.ext e1 e2
  have hlt : ∀ s ∈ ss, s < 10 := by
    intro s hs
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hs
    exact slot_lt F C (hval x hx).1 (hval x hx).2
  have hsslen : ss.length = 10 := by rw [hss, List.length_map, prs_length, hlen]
  have hperm : ss.Perm (List.range 10) := by
    apply (hnd.subperm (fun s hs => List.mem_range.mpr (hlt s hs))).perm_of_length_le
    simp [hsslen]
  obtain ⟨l', hl'⟩ := hlast
  have hslot0 : slot B H B.l (l'.count B.l) = 0 := by
    have hc : nib H B.l = l'.count B.l + 1 := by
      rw [← hH _ F.l10, hl']; simp
    unfold slot bkt
    rw [if_pos (by omega)]
    simp [bp, cum, show nib H B.l - 1 - List.count B.l l' = 0 by omega]
  have hlast0 : ∃ ss', ss = ss' ++ [0] := by
    refine ⟨(prs l' (fun _ => 0)).map (fun x => slot B H x.1 x.2), ?_⟩
    have e : ss = (prs l' (fun _ => 0)).map (fun x => slot B H x.1 x.2) ++ [slot B H B.l (l'.count B.l)] := by
      rw [hss, hpr, hl', prs_append, List.map_append]; simp
    rw [e, hslot0]
  set K := keyOf B.p B.t B.k B.cb ss 0 with hK
  have hKlt : K < 2 ^ B.p := keyOf_lt _ _ _ _ _ _
  have hpc : pcntN B.p K = pinArr B.p B.t B.k B.cb ss 0 := by
    rw [← pcnt_eq_pcntN, hK, pcnt_key _ _ _ _ _ _ (by norm_num) hnd]
  have hcid := count_id B.p B.t B.k B.cb ss 0 (by norm_num)
  have hcend : cend B.p B.t B.k B.cb ss 0 = B.f := by
    obtain ⟨ss', e⟩ := hlast0
    rw [e, cend_last _ _ _ _ _ _ _ (by have := F.p1; omega)]
    have := F.f0; unfold bv at this; exact this
  have hpinCar : pinCar B.p B.cb ss = ncB B := by
    unfold pinCar ncB
    rw [perm_sum hperm]
    rw [sumLT_trunc _ B.p (fun i hi => by simp [show ¬ i < B.p by omega]) 10 hp10]
    apply sumLT_congr
    intro i hi; simp [bv, hi]
  have himm1 : immCnt (B.p + B.t + B.k) ss = 10 - (B.p + B.t + B.k) := by
    unfold immCnt; rw [perm_sum hperm, sumLT_ge]
  have himm0 : immCnt (B.p + B.t) ss = 10 - (B.p + B.t) := by
    unfold immCnt; rw [perm_sum hperm, sumLT_ge]
  have hia := immArr_le B.p B.t B.k B.cb ss 0 (by norm_num)
  rw [himm0] at hia
  rw [hcend, hpinCar, himm1] at hcid
  have hbox : (boxK B).testBit K = true := by
    unfold boxK
    have hPA : pinArr B.p B.t B.k B.cb ss 0 ≤ hiB B ∧ loB B ≤ pinArr B.p B.t B.k B.cb ss 0 := by
      unfold loB hiB; have := F.ptk; omega
    apply orN_bit_of _ _ _ (pinArr B.p B.t B.k B.cb ss 0 - loB B) (by omega)
    rw [show loB B + (pinArr B.p B.t B.k B.cb ss 0 - loB B) = pcntN B.p K by omega]
    exact (pcsTab_spec hpcs B.p hp10 _ (pcntN_le _ _) K hKlt).mpr rfl
  obtain ⟨T', hT', hTT⟩ := hT
  have hfold := F.key T' hT'
  have hbit : (B.D.foldr (fun S acc => validK B S T' ||| acc) 0).testBit K = true := by
    have : (boxK B &&& B.D.foldr (fun S acc => validK B S T' ||| acc) 0).testBit K = true := by rw [hfold]; exact hbox
    rw [Nat.testBit_and, Bool.and_eq_true] at this; exact this.2
  obtain ⟨S, hS, hv⟩ := foldr_or_bit (fun S => validK B S T') B.D K hbit
  obtain ⟨hcons, hcov⟩ := validK_spec hms hp10 hKlt hv
  have SF := sChkV_facts S (mv B S) (F.sD S hS)
  set mt := fun s => nib (mv B S) s with hmt
  have hcpt : List.Forall₂ (Cpt B.p B.t B.k (fun s => nib B.iv s) mt) l ss := by
    have hl : l = pr.map Prod.fst := (prs_fst l _).symm
    rw [hss]
    conv => lhs; rw [hl]
    rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
    apply List.forall₂_same.mpr
    intro x hx
    obtain ⟨a1, a2⟩ := hval x hx
    have cl := slot_class F C a1 a2
    have hs10 := slot_lt F C a1 a2
    set s := slot B H x.1 x.2
    refine ⟨a1, SF.lt s hs10, fun h => (cl.1 h).symm, fun h1 h2 => ?_, fun h1 h2 => ?_, fun h1 => ?_⟩
    · have e := SF.tr (s - B.p) (by omega)
      rw [show B.p + (s - B.p) = s by omega] at e
      rw [← cl.2.1 h1 h2]; simp only [hmt]; omega
    · have e := (SF.imm (s - B.p - B.t) (by omega)).1 (by omega)
      rw [show B.p + B.t + (s - B.p - B.t) = s by omega] at e
      have := (cl.2.2 h1).1 (by omega)
      simp only [hmt]; omega
    · have e := (SF.imm (s - B.p - B.t) (by omega)).2 (by omega)
      rw [show B.p + B.t + (s - B.p - B.t) = s by omega] at e
      have := (cl.2.2 (by omega)).2 (by omega)
      simp only [hmt]; omega
  have hpin : PinOK B.p B.cb (fun s => nib B.iv s) mt K := by
    intro s hs
    have := hcons s hs
    simp only [hmt, SF.pin s hs]
    unfold bv at this; exact this
  have hcov' : ∀ y < 10, T.testBit y = true → ∃ s < B.p,
      (nib B.iv s + mt s + (if K.testBit s then 1 else 0)) % 10 = y := by
    intro y hy hTy
    have hT'y : T'.testBit y = true := by
      have : (T &&& T').testBit y = true := by rw [hTT]; exact hTy
      rw [Nat.testBit_and, Bool.and_eq_true] at this; exact this.2
    obtain ⟨s, hs, e⟩ := hcov y hy hT'y
    refine ⟨s, hs, ?_⟩
    simp only [hmt, SF.pin s hs]; unfold bv at e; exact e
  have hf : (if B.cb.testBit 0 then 1 else 0) = B.f := by have := F.f0; unfold bv at this; exact this
  have := word_sound B.p B.t B.k B.cb B.f T (fun s => nib B.iv s) mt l ss hlen hperm hcpt F.p1 hp10 hlast0 hf
    hpin hcov' SF.surj SF.lead
  exact ⟨_, _, this⟩
theorem digits_append_mul : ∀ (L : List ℕ) (q : ℕ), (∀ x ∈ L, x < 10) → 0 < q →
    Nat.digits 10 (Nat.ofDigits 10 L + 10 ^ L.length * q) = L ++ Nat.digits 10 q
  | [], q, _, _ => by simp
  | d :: L, q, h, hq => by
    have hd : d < 10 := h d List.mem_cons_self
    have ih := digits_append_mul L q (fun x hx => h x (List.mem_cons_of_mem _ hx)) hq
    have hpos : 0 < Nat.ofDigits 10 L + 10 ^ L.length * q := by positivity
    rw [Nat.ofDigits_cons, List.length_cons, pow_succ,
      show d + 10 * Nat.ofDigits 10 L + 10 ^ L.length * 10 * q = d + 10 * (Nat.ofDigits 10 L + 10 ^ L.length * q) by ring,
      Nat.digits_add 10 (by norm_num) d _ hd (Or.inr hpos.ne'), ih]
    rfl
def lowD (r : ℕ) : List ℕ := (List.range 10).map (fun i => r / 10 ^ i % 10)
theorem ofDigits_low (r : ℕ) : ∀ n, Nat.ofDigits 10 ((List.range n).map (fun i => r / 10 ^ i % 10)) = r % 10 ^ n
  | 0 => by simp [Nat.mod_one]
  | n + 1 => by
    rw [List.range_succ, List.map_append, Nat.ofDigits_append, ofDigits_low r n]
    simp only [List.map_cons, List.map_nil, List.length_map, List.length_range, Nat.ofDigits_singleton]
    rw [Nat.mod_pow_succ]
theorem lowD_len (r : ℕ) : (lowD r).length = 10 := by simp [lowD]
theorem lowD_lt (r : ℕ) : ∀ x ∈ lowD r, x < 10 := by
  intro x hx; simp only [lowD, List.mem_map] at hx; obtain ⟨i, _, rfl⟩ := hx; exact Nat.mod_lt _ (by norm_num)
theorem lowD_last (r : ℕ) : ∃ l', lowD r = l' ++ [r / 10 ^ 9 % 10] := by
  refine ⟨(List.range 9).map (fun i => r / 10 ^ i % 10), ?_⟩
  simp [lowD, List.range_succ]
theorem digits_split (N : ℕ) (h : 10 ^ 10 ≤ N) :
    Nat.digits 10 N = lowD N ++ Nat.digits 10 (N / 10 ^ 10) := by
  have hq : 0 < N / 10 ^ 10 := Nat.div_pos h (by positivity)
  have := digits_append_mul (lowD N) (N / 10 ^ 10) (lowD_lt N) hq
  have hof : Nat.ofDigits 10 (lowD N) = N % 10 ^ 10 := ofDigits_low N 10
  rw [hof, lowD_len, Nat.mod_add_div] at this
  exact this
def lastNon9 (q : ℕ) : Option ℕ :=
  if q = 0 then none else if q % 10 = 9 then lastNon9 (q / 10) else some (q % 10)
decreasing_by omega
theorem lastNon9_spec : ∀ q, 0 < q → ∀ e, lastNon9 q = some e →
    e ≤ 8 ∧ e + 1 ∈ Nat.digits 10 (q + 1) ∧ (q % 10 = 9 → 0 ∈ Nat.digits 10 (q + 1)) ∧
    ∀ d ∈ Nat.digits 10 q, d ∈ Nat.digits 10 (q + 1) ∨ d = e ∨ (q % 10 = 9 ∧ d = 9) := by
  intro q
  induction q using Nat.strong_induction_on with
  | _ q ih =>
    intro hq e he
    rw [lastNon9, if_neg (by omega)] at he
    by_cases h9 : q % 10 = 9
    · rw [if_pos h9] at he
      have hq' : 0 < q / 10 := by
        by_contra hc
        have : q / 10 = 0 := by omega
        rw [this, lastNon9, if_pos rfl] at he; simp at he
      obtain ⟨h1, h2, _, h4⟩ := ih (q / 10) (by omega) hq' e he
      have eq1 : q + 1 = 0 + 10 * (q / 10 + 1) := by omega
      have eq2 : q = 9 + 10 * (q / 10) := by omega
      have d1 : Nat.digits 10 (q + 1) = 0 :: Nat.digits 10 (q / 10 + 1) := by
        rw [eq1]; exact Nat.digits_add 10 (by norm_num) 0 _ (by norm_num) (Or.inr (by omega))
      have d2 : Nat.digits 10 q = 9 :: Nat.digits 10 (q / 10) := by
        conv_lhs => rw [eq2]
        exact Nat.digits_add 10 (by norm_num) 9 _ (by norm_num) (Or.inr (by omega))
      refine ⟨h1, by rw [d1]; exact List.mem_cons_of_mem _ h2, fun _ => by rw [d1]; exact List.mem_cons_self, ?_⟩
      intro d hd
      rw [d2] at hd
      rcases List.mem_cons.mp hd with rfl | hd
      · right; right; exact ⟨h9, rfl⟩
      · rcases h4 d hd with h | h | h
        · left; rw [d1]; exact List.mem_cons_of_mem _ h
        · right; left; exact h
        · right; right; exact ⟨h9, h.2⟩
    · rw [if_neg h9] at he
      have he' : e = q % 10 := (Option.some.inj he).symm
      subst he'
      have hlt : q % 10 < 9 := by have := Nat.mod_lt q (show 10 > 0 by norm_num); omega
      have eq1 : q + 1 = (q % 10 + 1) + 10 * (q / 10) := by omega
      have eq2 : q = q % 10 + 10 * (q / 10) := by omega
      have d1 : Nat.digits 10 (q + 1) = (q % 10 + 1) :: Nat.digits 10 (q / 10) := by
        rw [eq1]; exact Nat.digits_add 10 (by norm_num) _ _ (by omega) (Or.inl (by omega))
      have d2 : Nat.digits 10 q = q % 10 :: Nat.digits 10 (q / 10) := Nat.digits_def' (by norm_num) hq
      refine ⟨by omega, by rw [d1]; exact List.mem_cons_self, fun h => absurd h h9, ?_⟩
      intro d hd
      rw [d2] at hd
      rcases List.mem_cons.mp hd with rfl | hd
      · right; left; rfl
      · left; rw [d1]; exact List.mem_cons_of_mem _ hd
def enumH (chk : ℕ → Bool) : List ℕ → ℕ → ℕ → Bool
  | [], rem, acc => !Nat.beq rem 0 || chk acc
  | v :: vs, rem, acc => allLT rem (fun x => enumH chk vs (rem - (x + 1)) (acc + ((x + 1) <<< (4 * v))))
structure Grp where
  l : ℕ
  R : ℕ
  f0 : List Blk
  f1 : List Blk
def valsOf (R : ℕ) : List ℕ := (List.range 10).filter (fun v => R.testBit v)
def profT (R e J : ℕ) : ℕ :=
  ((R ||| (1 <<< e) ||| (if J = 1 then 1 <<< 9 else 0)) &&& (((1 <<< 10) - 1) ^^^ (1 <<< (e + 1)))) &&&
    (if J = 1 then ((1 <<< 10) - 1) ^^^ 1 else (1 <<< 10) - 1)
def profs (R : ℕ) : List ℕ :=
  ((List.range 9).flatMap (fun e => [profT R e 0, profT R e 1])) ++
    (if Nat.beq (R &&& ((1 <<< 9) - 1)) ((1 <<< 9) - 1) then [((1 <<< 10) - 1) ^^^ 3] else [])
def coverF1 (G : Grp) (H T : ℕ) : Bool := G.f1.any (fun B => B.Ts.any (fun T' => Nat.beq (T &&& T') T) && cellOK B H)
def cellCov (G : Grp) (H : ℕ) : Bool :=
  G.f0.any (fun B => cellOK B H) || (profs G.R).all (fun T => coverF1 G H T)
def gChk (G : Grp) : Bool :=
  G.f0.all (fun B => bChk B && Nat.beq B.l G.l && Nat.beq B.R G.R && Nat.beq B.f 0 &&
    B.Ts.any (fun T => Nat.beq (G.R &&& T) G.R)) &&
  G.f1.all (fun B => bChk B && Nat.beq B.l G.l && Nat.beq B.R G.R && Nat.beq B.f 1) &&
  enumH (cellCov G) (valsOf G.R) 10 0
theorem nib_eq_mod (x i : ℕ) : nib x i = x / 16 ^ i % 16 := by
  unfold nib
  rw [Nat.shiftRight_eq_div_pow, show (15 : ℕ) = 2 ^ 4 - 1 by norm_num, Nat.and_two_pow_sub_one_eq_mod,
    show 2 ^ (4 * i) = 16 ^ i by rw [pow_mul]; norm_num]
theorem shl4 (c v : ℕ) : c <<< (4 * v) = c * 16 ^ v := by
  rw [Nat.shiftLeft_eq, pow_mul]; norm_num
def packH (c : ℕ → ℕ) (n : ℕ) : ℕ := sumLT n (fun v => c v <<< (4 * v))
theorem packH_lt (c : ℕ → ℕ) (hc : ∀ v, c v < 16) : ∀ n, packH c n < 16 ^ n
  | 0 => by simp [packH, sumLT]
  | n + 1 => by
    have ih := packH_lt c hc n
    show packH c n + c n <<< (4 * n) < 16 ^ (n + 1)
    rw [shl4, pow_succ]
    have := hc n
    nlinarith
theorem nib_packH (c : ℕ → ℕ) (hc : ∀ v, c v < 16) : ∀ n u, u < n → nib (packH c n) u = c u
  | 0, u, h => by omega
  | n + 1, u, h => by
    rw [nib_eq_mod]
    show (packH c n + c n <<< (4 * n)) / 16 ^ u % 16 = c u
    rw [shl4]
    have hlt := packH_lt c hc n
    rcases Nat.lt_succ_iff_lt_or_eq.mp h with hu | rfl
    · have ih := nib_packH c hc n u hu
      rw [nib_eq_mod] at ih
      obtain ⟨m, hm⟩ : ∃ m, 16 ^ n = 16 ^ u * 16 * m := ⟨16 ^ (n - u - 1), by
        rw [← pow_succ, ← pow_add]; congr 1; omega⟩
      rw [hm, show c n * (16 ^ u * 16 * m) = 16 ^ u * (16 * (c n * m)) by ring,
        Nat.add_mul_div_left _ _ (by positivity), Nat.add_mul_mod_self_left]
      exact ih
    · rw [Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hlt, zero_add]
      exact Nat.mod_eq_of_lt (hc _)
theorem enumH_spec (chk : ℕ → Bool) : ∀ (vals : List ℕ) (rem acc : ℕ) (c : ℕ → ℕ),
    enumH chk vals rem acc = true → (∀ v ∈ vals, 1 ≤ c v) → (vals.map c).sum = rem →
    chk (acc + (vals.map (fun v => c v <<< (4 * v))).sum) = true
  | [], rem, acc, c, h, _, hs => by
    simp only [List.map_nil, List.sum_nil] at hs ⊢
    subst hs; simpa [enumH] using h
  | v :: vs, rem, acc, c, h, hc, hs => by
    simp only [List.map_cons, List.sum_cons] at hs ⊢
    have h1 := hc v List.mem_cons_self
    simp only [enumH] at h
    have := (allLT_iff _ rem).mp h (c v - 1) (by omega)
    have h2 := enumH_spec chk vs (rem - (c v - 1 + 1)) (acc + ((c v - 1 + 1) <<< (4 * v))) c this
      (fun w hw => hc w (List.mem_cons_of_mem _ hw)) (by omega)
    rw [show c v - 1 + 1 = c v by omega] at h2
    rwa [← add_assoc]
theorem sum_filter_range (P : ℕ → Bool) (f : ℕ → ℕ) (hf : ∀ v, P v = false → f v = 0) :
    ∀ n, (((List.range n).filter P).map f).sum = sumLT n f
  | 0 => rfl
  | n + 1 => by
    rw [List.range_succ, List.filter_append, List.map_append, List.sum_append, sum_filter_range P f hf n]
    show _ = sumLT n f + f n
    by_cases hp : P n = true
    · simp [List.filter, hp]
    · have : P n = false := by simpa using hp
      simp [List.filter, this, hf n this]
theorem count_sum : ∀ (l : List ℕ), (∀ d ∈ l, d < 10) → sumLT 10 (fun v => l.count v) = l.length
  | [], _ => by simp only [List.count_nil]; rfl
  | d :: l, h => by
    have ih := count_sum l (fun x hx => h x (List.mem_cons_of_mem _ hx))
    have hd := h d List.mem_cons_self
    simp only [List.count_cons, List.length_cons]
    rw [← ih]
    rw [sumLT_eq, sumLT_eq, Finset.sum_add_distrib]
    congr 1
    simp only [beq_iff_eq]
    rw [Finset.sum_ite_eq (Finset.range 10) d (fun _ => 1)]
    simp [hd]
theorem lastNon9_none : ∀ q, 0 < q → lastNon9 q = none →
    (∀ d ∈ Nat.digits 10 q, d = 9) ∧ 0 ∈ Nat.digits 10 (q + 1) ∧ 1 ∈ Nat.digits 10 (q + 1) := by
  intro q
  induction q using Nat.strong_induction_on with
  | _ q ih =>
    intro hq he
    rw [lastNon9, if_neg (by omega)] at he
    by_cases h9 : q % 10 = 9
    · rw [if_pos h9] at he
      have eq1 : q + 1 = 0 + 10 * (q / 10 + 1) := by omega
      have d1 : Nat.digits 10 (q + 1) = 0 :: Nat.digits 10 (q / 10 + 1) := by
        rw [eq1]; exact Nat.digits_add 10 (by norm_num) 0 _ (by norm_num) (Or.inr (by omega))
      have d2 : Nat.digits 10 q = 9 :: Nat.digits 10 (q / 10) := by
        rw [Nat.digits_def' (by norm_num) hq, h9]
      by_cases hq' : q / 10 = 0
      · rw [d1, d2, hq']
        refine ⟨by simp, List.mem_cons_self, by simp⟩
      · obtain ⟨a, _, b⟩ := ih (q / 10) (by omega) (by omega) he
        refine ⟨?_, by rw [d1]; exact List.mem_cons_self, by rw [d1]; exact List.mem_cons_of_mem _ b⟩
        intro d hd; rw [d2] at hd
        rcases List.mem_cons.mp hd with rfl | hd
        · rfl
        · exact a d hd
    · rw [if_neg h9] at he; simp at he
theorem tb_full {d : ℕ} (hd : d < 10) : ((1 <<< 10) - 1 : ℕ).testBit d = true := by
  rw [Nat.one_shiftLeft, Nat.testBit_two_pow_sub_one]; simpa using hd
theorem tb_shl (e d : ℕ) : (1 <<< e : ℕ).testBit d = decide (e = d) := by
  rw [Nat.one_shiftLeft, Nat.testBit_two_pow]
theorem profT_bit (R e J d : ℕ) (hd : d < 10) (hJ : J ≤ 1)
    (h1 : R.testBit d = true ∨ d = e ∨ (J = 1 ∧ d = 9)) (h2 : d ≠ e + 1) (h3 : ¬ (J = 1 ∧ d = 0)) :
    (profT R e J).testBit d = true := by
  unfold profT
  rw [Nat.testBit_and, Nat.testBit_and, Bool.and_eq_true, Bool.and_eq_true]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [Nat.testBit_or, Nat.testBit_or, Bool.or_eq_true, Bool.or_eq_true]
    rcases h1 with h | rfl | ⟨rfl, rfl⟩
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr (by rw [tb_shl]; simp))
    · right; rw [if_pos rfl, tb_shl]; simp
  · rw [Nat.testBit_xor, tb_full hd, tb_shl]
    have : ¬ (e + 1 = d) := fun h => h2 h.symm
    simp [this]
  · by_cases hJ1 : J = 1
    · rw [if_pos hJ1, Nat.testBit_xor, tb_full hd]
      have : d ≠ 0 := fun h => h3 ⟨hJ1, h⟩
      rw [Nat.testBit_one_eq_true_iff_self_eq_zero.not.mpr this |> Bool.of_not_eq_true]
      rfl
    · rw [if_neg hJ1]; exact tb_full hd
theorem testBit_orB10 (N v : ℕ) : (orB 10 (fun i => N / 10 ^ i % 10)).testBit v = true ↔ v ∈ lowD N := by
  rw [orB_bit]; simp [lowD, List.mem_map, eq_comm]
theorem orB10_lt (N : ℕ) : orB 10 (fun i => N / 10 ^ i % 10) < 1024 := by
  have : ∀ n, orB n (fun i => N / 10 ^ i % 10) < 2 ^ 10 := by
    intro n
    induction n with
    | zero => simp [orB]
    | succ n ih =>
      show orB n _ ||| (1 <<< (N / 10 ^ n % 10)) < 2 ^ 10
      apply Nat.or_lt_two_pow ih
      rw [Nat.one_shiftLeft]
      exact Nat.pow_lt_pow_right (by norm_num) (Nat.mod_lt _ (by norm_num))
  simpa using this 10
theorem lead_mem (N : ℕ) : (orB 10 (fun i => N / 10 ^ i % 10)).testBit (N / 10 ^ 9 % 10) = true :=
  (orB_bit _ 10 _).mpr ⟨9, by norm_num, rfl⟩
theorem card_image_eq (N : ℕ) :
    ((Finset.range 10).image (fun i => N / 10 ^ i % 10)).card = pcntN 10 (orB 10 (fun i => N / 10 ^ i % 10)) := by
  set Rm := orB 10 (fun i => N / 10 ^ i % 10)
  have hsub : (Finset.range 10).image (fun i => N / 10 ^ i % 10) =
      (Finset.range 10).filter (fun v => Rm.testBit v = true) := by
    ext v
    simp only [Finset.mem_image, Finset.mem_range, Finset.mem_filter]
    rw [orB_bit]
    constructor
    · rintro ⟨i, hi, rfl⟩; exact ⟨Nat.mod_lt _ (by norm_num), i, hi, rfl⟩
    · rintro ⟨_, i, hi, rfl⟩; exact ⟨i, hi, rfl⟩
  rw [hsub, Finset.card_filter]
  have : ∀ n, ∑ v ∈ Finset.range n, (if Rm.testBit v = true then 1 else 0) = pcntN n Rm := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [Finset.sum_range_succ, ih]; simp [pcntN, bv]
  exact this 10
theorem mem_image_iff (N d : ℕ) : d ∈ (Finset.range 10).image (fun i => N / 10 ^ i % 10) ↔
    (orB 10 (fun i => N / 10 ^ i % 10)).testBit d = true := by
  rw [orB_bit]; simp [Finset.mem_image]
def unD (w blob : ℕ) (n : ℕ) : List ℕ :=
  Nat.rec (motive := fun _ => List ℕ) [] (fun i acc => ((blob >>> (w * i)) % (1 <<< w)) :: acc) n
def rb (p t k cb iv tv th q tm : ℕ) (Ts : List ℕ) (n blob : ℕ) : ℕ → ℕ → ℕ → Blk :=
  fun l R f => ⟨l, f, R, p, t, k, cb, iv, tv, th, q, tm, Ts, unD (4 * p) blob n⟩
def mkG (l R : ℕ) (a b : List (ℕ → ℕ → ℕ → Blk)) : Grp :=
  ⟨l, R, a.map (fun r => r l R 0), b.map (fun r => r l R 1)⟩
def perm10 (p : ℕ) : ℕ := Nat.rec (motive := fun _ => ℕ) 1 (fun i acc => acc * (10 - i)) p
def unRk : ℕ → List ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _ => 0
  | n + 1, av, r, s => ((av.getD (r % av.length) 0) <<< (4 * s)) |||
      unRk n (av.eraseIdx (r % av.length)) (r / av.length) (s + 1)
def unDR (p blob n : ℕ) : List ℕ :=
  Nat.rec (motive := fun _ => List ℕ) [] (fun i acc => unRk p (List.range 10) (blob / perm10 p ^ i % perm10 p) 0 :: acc) n
def selAux : List ℕ → ℕ → ℕ → List ℕ
  | [], _, _ => []
  | x :: xs, m, i => if m.testBit i then x :: selAux xs m (i + 1) else selAux xs m (i + 1)
def selT (R m : ℕ) : List ℕ := selAux (R :: profs R) m 0
def rbr (p t k cb iv tv th q tm m n blob : ℕ) : ℕ → ℕ → ℕ → Blk :=
  fun l R f => ⟨l, f, R, p, t, k, cb, iv, tv, th, q, tm, selT R m, unDR p blob n⟩
def wordsF (c : ℕ → ℕ) : ℕ → List (List ℕ)
  | 0 => if allLT 10 (fun v => Nat.beq (c v) 0) then [[]] else []
  | n + 1 => (List.range 10).flatMap (fun v =>
      if 0 < c v then (wordsF (fun u => if u = v then c u - 1 else c u) n).map (v :: ·) else [])
theorem mem_wordsF : ∀ (w : List ℕ) (c : ℕ → ℕ), (∀ d ∈ w, d < 10) → (∀ v < 10, w.count v = c v) →
    w ∈ wordsF c w.length
  | [], c, _, hc => by
    simp only [List.length_nil, wordsF]
    rw [if_pos]
    · simp
    · apply (allLT_iff _ _).mpr
      intro v hv
      rw [← hc v hv]
      simp
  | v :: w, c, hd, hc => by
    simp only [List.length_cons, wordsF]
    rw [List.mem_flatMap]
    have hv : v < 10 := hd v List.mem_cons_self
    refine ⟨v, List.mem_range.mpr hv, ?_⟩
    have hpos : 0 < c v := by rw [← hc v hv]; simp
    rw [if_pos hpos]
    apply List.mem_map_of_mem
    apply mem_wordsF w
    · intro d hdw; exact hd d (List.mem_cons_of_mem _ hdw)
    · intro u hu
      have := hc u hu
      rw [List.count_cons] at this
      by_cases huv : u = v
      · subst huv; simp at this ⊢; omega
      · rw [if_neg huv]
        have hne : (v == u) = false := by simp; omega
        rw [hne] at this; simpa using this
def ofD : List ℕ → ℕ
  | [] => 0
  | d :: ds => d + 10 * ofD ds
theorem ofD_eq : ∀ w, ofD w = Nat.ofDigits 10 w
  | [] => rfl
  | d :: ds => by simp [ofD, Nat.ofDigits, ofD_eq ds]
def lowM (s : ℕ) : ℕ := orB 10 (fun i => s / 10 ^ i % 10)
def covers (s T : ℕ) : Bool := Nat.beq (T &&& lowM s) T
def pandW (M : ℕ) : Bool := Nat.ble (10 ^ 9) M && Nat.blt M (10 ^ 10) && Nat.beq (lowM M) 1023
def f0ok (w : List ℕ) (R M : ℕ) : Bool :=
  pandW M && Nat.blt (ofD w + M) (10 ^ 10) && covers (ofD w + M) R
def f1ok (w : List ℕ) (T M : ℕ) : Bool :=
  pandW M && Nat.ble (10 ^ 10) (ofD w + M) && Nat.blt (ofD w + M) (2 * 10 ^ 10) && covers (ofD w + M - 10 ^ 10) T
def wOK (R : ℕ) (w : List ℕ) (ms : List ℕ) : Bool :=
  ms.any (fun M => f0ok w R M) || (profs R).all (fun T => ms.any (fun M => f1ok w T M))
def allZ (f : List ℕ → List ℕ → Bool) : List (List ℕ) → List (List ℕ) → Bool
  | [], [] => true
  | a :: as, b :: bs => f a b && allZ f as bs
  | _, _ => false
theorem allZ_mem (f : List ℕ → List ℕ → Bool) : ∀ (as bs : List (List ℕ)), allZ f as bs = true →
    ∀ a ∈ as, ∃ b, f a b = true
  | [], _, _, a, ha => by simp at ha
  | a0 :: as, [], h, a, ha => by simp [allZ] at h
  | a0 :: as, b :: bs, h, a, ha => by
    simp only [allZ, Bool.and_eq_true] at h
    rcases List.mem_cons.mp ha with rfl | ha'
    · exact ⟨b, h.1⟩
    · exact allZ_mem f as bs h.2 a ha'
structure FB where
  H : ℕ
  ms : List (List ℕ)
def fbOK (R l : ℕ) (E : FB) : Bool :=
  allZ (fun w ms => wOK R (w ++ [l]) ms) (wordsF (fun v => nib E.H v - (if v = l then 1 else 0)) 9) E.ms
theorem lowM_bit (s d : ℕ) : (lowM s).testBit d = true ↔ d ∈ lowD s := by
  unfold lowM lowD; rw [orB_bit]; simp [List.mem_map, eq_comm]
theorem digits_of_ten (M : ℕ) (h1 : 10 ^ 9 ≤ M) (h2 : M < 10 ^ 10) : Nat.digits 10 M = lowD M := by
  have hof : Nat.ofDigits 10 (lowD M) = M := by unfold lowD; rw [ofDigits_low M 10]; exact Nat.mod_eq_of_lt h2
  conv => lhs; rw [← hof]
  apply Nat.digits_ofDigits _ (by norm_num) _ (lowD_lt M)
  intro hne
  have : (lowD M).getLast hne = M / 10 ^ 9 % 10 := by
    obtain ⟨l', e⟩ := lowD_last M
    simp only [e]; simp
  rw [this]
  have : M / 10 ^ 9 < 10 := by
    apply Nat.div_lt_of_lt_mul; calc M < 10 ^ 10 := h2
      _ = 10 ^ 9 * 10 := by norm_num
  rw [Nat.mod_eq_of_lt this]
  exact (Nat.div_pos h1 (by positivity)).ne'
theorem pandW_spec (M : ℕ) (h : pandW M = true) : (∀ d < 10, d ∈ Nat.digits 10 M) ∧ M < 10 ^ 10 := by
  unfold pandW at h
  simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine ⟨fun d hd => ?_, h2⟩
  rw [digits_of_ten M h1 h2, ← lowM_bit, Nat.eq_of_beq_eq_true h3]
  exact tb_full hd
theorem digits_low_add (s q : ℕ) (hs : s < 10 ^ 10) (hq : 0 < q) :
    Nat.digits 10 (s + 10 ^ 10 * q) = lowD s ++ Nat.digits 10 q := by
  have := digits_append_mul (lowD s) q (lowD_lt s) hq
  have hof : Nat.ofDigits 10 (lowD s) = s := by unfold lowD; rw [ofDigits_low s 10]; exact Nat.mod_eq_of_lt hs
  rw [lowD_len, hof] at this
  exact this
theorem prof_exists (N R : ℕ) (hN : 10 ^ 10 ≤ N) (hpand : ∀ d < 10, d ∈ Nat.digits 10 N)
    (hRv : ∀ v, R.testBit v = true ↔ v ∈ lowD N) :
    ∃ T ∈ profs R, ∀ d < 10, d ∉ Nat.digits 10 (N / 10 ^ 10 + 1) →
      d ∈ lowD N ∨ d ∈ Nat.digits 10 (N / 10 ^ 10) → T.testBit d = true := by
  set q := N / 10 ^ 10 with hq
  have hq0 : 0 < q := Nat.div_pos hN (by positivity)
  have hdl : Nat.digits 10 N = lowD N ++ Nat.digits 10 q := digits_split N hN
  rcases hlq : lastNon9 q with _ | e
  · obtain ⟨h9, h0, h1'⟩ := lastNon9_none q hq0 hlq
    have hR9 : R &&& ((1 <<< 9) - 1) = (1 <<< 9) - 1 := by
      apply Nat.eq_of_testBit_eq
      intro i
      rw [Nat.testBit_and]
      by_cases hi : i < 9
      · have him : (((1 <<< 9) - 1 : ℕ)).testBit i = true := by
          rw [Nat.one_shiftLeft, Nat.testBit_two_pow_sub_one]; simpa using hi
        rw [him]
        have hin := hpand i (by omega)
        rw [hdl] at hin
        rcases List.mem_append.mp hin with h | h
        · rw [(hRv i).mpr h]; rfl
        · have := h9 i h; omega
      · have him : (((1 <<< 9) - 1 : ℕ)).testBit i = false := by
          rw [Nat.one_shiftLeft, Nat.testBit_two_pow_sub_one]; simpa using hi
        rw [him]; simp
    refine ⟨((1 <<< 10) - 1) ^^^ 3, ?_, ?_⟩
    · unfold profs
      rw [show Nat.beq (R &&& ((1 <<< 9) - 1)) ((1 <<< 9) - 1) = true by rw [hR9]; exact Nat.beq_refl _]
      simp
    · intro d hd hn _
      have hd0 : d ≠ 0 := fun h => hn (h ▸ h0)
      have hd1 : d ≠ 1 := fun h => hn (h ▸ h1')
      rw [Nat.testBit_xor, tb_full hd]
      have : (3 : ℕ).testBit d = false := by
        rcases Nat.lt_or_ge d 2 with h | h
        · omega
        · exact Nat.testBit_eq_false_of_lt (by calc (3 : ℕ) < 2 ^ 2 := by norm_num
            _ ≤ 2 ^ d := Nat.pow_le_pow_right (by norm_num) h)
      rw [this]; rfl
  · obtain ⟨he8, he1, hJ0, hdq⟩ := lastNon9_spec q hq0 e hlq
    set J := if q % 10 = 9 then 1 else 0 with hJ
    refine ⟨profT R e J, ?_, ?_⟩
    · unfold profs
      apply List.mem_append_left
      rw [List.mem_flatMap]
      refine ⟨e, List.mem_range.mpr (by omega), ?_⟩
      by_cases h : q % 10 = 9 <;> simp [hJ, h]
    · intro d hd hn hdlq
      apply profT_bit _ _ _ _ hd (by rw [hJ]; split_ifs <;> omega)
      · rcases hdlq with h | h
        · exact Or.inl ((hRv d).mpr h)
        · rcases hdq d h with h' | h' | ⟨h9, h'⟩
          · exact absurd h' hn
          · exact Or.inr (Or.inl h')
          · exact Or.inr (Or.inr ⟨by rw [hJ, if_pos h9], h'⟩)
      · intro h; rw [h] at hn; exact hn he1
      · intro ⟨h1J, h0⟩
        have h9 : q % 10 = 9 := by by_contra hc; rw [hJ, if_neg hc] at h1J; omega
        rw [h0] at hn; exact hn (hJ0 h9)
theorem fb_word (N R : ℕ) (hN : 10 ^ 10 ≤ N) (hpand : ∀ d < 10, d ∈ Nat.digits 10 N)
    (hRv : ∀ v, R.testBit v = true ↔ v ∈ lowD N) (ms : List ℕ) (h : wOK R (lowD N) ms = true) :
    ∃ M, (∀ d < 10, d ∈ Nat.digits 10 M) ∧ M < 10 ^ 10 ∧ ∀ d < 10, d ∈ Nat.digits 10 (N + M) := by
  set q := N / 10 ^ 10 with hq
  have hq0 : 0 < q := Nat.div_pos hN (by positivity)
  have hdl : Nat.digits 10 N = lowD N ++ Nat.digits 10 q := digits_split N hN
  have hof : ofD (lowD N) = N % 10 ^ 10 := by rw [ofD_eq]; exact ofDigits_low N 10
  have hNsplit : N = ofD (lowD N) + 10 ^ 10 * q := by rw [hof]; exact (Nat.mod_add_div N _).symm
  unfold wOK at h
  rw [Bool.or_eq_true] at h
  rcases h with h0 | h1
  · obtain ⟨M, -, hM⟩ := List.any_eq_true.mp h0
    unfold f0ok at hM
    simp only [Bool.and_eq_true, Nat.blt_eq] at hM
    obtain ⟨⟨hp, hlt⟩, hcov⟩ := hM
    obtain ⟨hMd, hM10⟩ := pandW_spec M hp
    refine ⟨M, hMd, hM10, ?_⟩
    have hNM : N + M = (ofD (lowD N) + M) + 10 ^ 10 * q := by omega
    rw [hNM, digits_low_add _ q hlt hq0]
    intro d hd
    have := hpand d hd
    rw [hdl] at this
    rcases List.mem_append.mp this with hm | hm
    · apply List.mem_append_left
      rw [← lowM_bit]
      have hc := Nat.eq_of_beq_eq_true hcov
      have hb : R.testBit d = true := (hRv d).mpr hm
      have : (R &&& lowM (ofD (lowD N) + M)).testBit d = true := by rw [hc]; exact hb
      rw [Nat.testBit_and, Bool.and_eq_true] at this; exact this.2
    · exact List.mem_append_right _ hm
  · obtain ⟨T, hTm, hTbit⟩ := prof_exists N R hN hpand hRv
    have := List.all_eq_true.mp h1 T hTm
    obtain ⟨M, -, hM⟩ := List.any_eq_true.mp this
    unfold f1ok at hM
    simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at hM
    obtain ⟨⟨⟨hp, hge⟩, hlt⟩, hcov⟩ := hM
    obtain ⟨hMd, hM10⟩ := pandW_spec M hp
    refine ⟨M, hMd, hM10, ?_⟩
    have hNM : N + M = (ofD (lowD N) + M - 10 ^ 10) + 10 ^ 10 * (q + 1) := by
      rw [Nat.mul_add, Nat.mul_one]; omega
    rw [hNM, digits_low_add _ (q + 1) (by omega) (by omega)]
    intro d hd
    by_cases hdq : d ∈ Nat.digits 10 (q + 1)
    · exact List.mem_append_right _ hdq
    · apply List.mem_append_left
      have := hpand d hd
      rw [hdl] at this
      have hb := hTbit d hd hdq (List.mem_append.mp this)
      rw [← lowM_bit]
      have hc := Nat.eq_of_beq_eq_true hcov
      have : (T &&& lowM (ofD (lowD N) + M - 10 ^ 10)).testBit d = true := by rw [hc]; exact hb
      rw [Nat.testBit_and, Bool.and_eq_true] at this; exact this.2
theorem fb_cell (N R l : ℕ) (E : FB) (hN : 10 ^ 10 ≤ N) (hpand : ∀ d < 10, d ∈ Nat.digits 10 N)
    (hRv : ∀ v, R.testBit v = true ↔ v ∈ lowD N) (hl : l = N / 10 ^ 9 % 10)
    (hH : ∀ v < 10, (lowD N).count v = nib E.H v) (h : fbOK R l E = true) :
    ∃ M, (∀ d < 10, d ∈ Nat.digits 10 M) ∧ M < 10 ^ 10 ∧ ∀ d < 10, d ∈ Nat.digits 10 (N + M) := by
  obtain ⟨l', hl'⟩ := lowD_last N
  rw [← hl] at hl'
  have hlen : l'.length = 9 := by
    have := lowD_len N; rw [hl', List.length_append] at this; simpa using this
  have hdig : ∀ d ∈ l', d < 10 := fun d hd => lowD_lt N d (by rw [hl']; exact List.mem_append_left _ hd)
  have hcnt : ∀ v < 10, l'.count v = nib E.H v - (if v = l then 1 else 0) := by
    intro v hv
    have := hH v hv
    rw [hl', List.count_append] at this
    by_cases hvl : v = l
    · subst hvl
      rw [List.count_singleton_self] at this
      rw [if_pos rfl]; omega
    · rw [if_neg hvl]
      have h0 : List.count v [l] = 0 := List.count_eq_zero.mpr (by simp; omega)
      omega
  have hmem := mem_wordsF l' _ hdig hcnt
  rw [hlen] at hmem
  obtain ⟨ms, hms⟩ := allZ_mem _ _ _ h l' hmem
  rw [← hl'] at hms
  exact fb_word N R hN hpand hRv ms hms
structure FGrp where
  G : Grp
  fb : List FB
def fChk (F : FGrp) : Bool :=
  F.G.f0.all (fun B => bChk B && Nat.beq B.l F.G.l && Nat.beq B.R F.G.R && Nat.beq B.f 0 &&
    B.Ts.any (fun T => Nat.beq (F.G.R &&& T) F.G.R)) &&
  F.G.f1.all (fun B => bChk B && Nat.beq B.l F.G.l && Nat.beq B.R F.G.R && Nat.beq B.f 1) &&
  enumH (fun H => cellCov F.G H || F.fb.any (fun E => Nat.beq E.H H && fbOK F.G.R F.G.l E)) (valsOf F.G.R) 10 0
def fMeta (F : FGrp) : Bool :=
  F.G.f0.all (fun B => Nat.beq B.l F.G.l && Nat.beq B.R F.G.R && Nat.beq B.f 0 &&
    B.Ts.any (fun T => Nat.beq (F.G.R &&& T) F.G.R)) &&
  F.G.f1.all (fun B => Nat.beq B.l F.G.l && Nat.beq B.R F.G.R && Nat.beq B.f 1) &&
  enumH (fun H => cellCov F.G H || F.fb.any (fun E => Nat.beq E.H H && fbOK F.G.R F.G.l E)) (valsOf F.G.R) 10 0
theorem fChk_of (F : FGrp) (hm : fMeta F = true) (hb : ∀ B ∈ F.G.f0 ++ F.G.f1, bChk B = true) :
    fChk F = true := by
  unfold fMeta at hm
  unfold fChk
  simp only [Bool.and_eq_true, List.all_eq_true] at hm ⊢
  obtain ⟨⟨h0, h1⟩, he⟩ := hm
  refine ⟨⟨fun B hB => ?_, fun B hB => ?_⟩, he⟩
  · obtain ⟨⟨⟨a, b⟩, c⟩, d⟩ := h0 B hB
    exact ⟨⟨⟨⟨hb B (List.mem_append_left _ hB), a⟩, b⟩, c⟩, d⟩
  · obtain ⟨⟨a, b⟩, c⟩ := h1 B hB
    exact ⟨⟨⟨hb B (List.mem_append_right _ hB), a⟩, b⟩, c⟩
theorem fChk_of2 (F : FGrp) (c0 c1 : List (List Blk)) (h0 : F.G.f0 = c0.flatten) (h1 : F.G.f1 = c1.flatten)
    (hm : fMeta F = true) (hc : ∀ c ∈ c0 ++ c1, c.all bChk = true) : fChk F = true := by
  apply fChk_of F hm
  intro B hB
  rw [h0, h1, ← List.flatten_append] at hB
  obtain ⟨c, hc', hBc⟩ := List.mem_flatten.mp hB
  exact List.all_eq_true.mp (hc c hc') B hBc
theorem leaf_core (gs : List FGrp) (hg : ∀ F ∈ gs, fChk F = true) (hms : msTab = true) (hpcs : pcsTab = true)
    (N : ℕ) (hN : 10 ^ 10 ≤ N) (hpand : ∀ d < 10, d ∈ Nat.digits 10 N)
    (hG : ∃ F ∈ gs, F.G.l = N / 10 ^ 9 % 10 ∧ F.G.R = orB 10 (fun i => N / 10 ^ i % 10)) :
    ∃ M, (∀ d < 10, d ∈ Nat.digits 10 M) ∧ M < 10 ^ 10 ∧ ∀ d < 10, d ∈ Nat.digits 10 (N + M) := by
  obtain ⟨F, hFm, hGl, hGR⟩ := hG
  have hgc := hg F hFm
  unfold fChk at hgc
  simp only [Bool.and_eq_true, List.all_eq_true] at hgc
  obtain ⟨⟨hf0, hf1⟩, hen⟩ := hgc
  set G := F.G with hGdef
  set l := lowD N with hl
  set q := N / 10 ^ 10 with hq
  have hq0 : 0 < q := Nat.div_pos hN (by positivity)
  have hdl : Nat.digits 10 N = l ++ Nat.digits 10 q := digits_split N hN
  have hlen : l.length = 10 := lowD_len N
  have hdig : ∀ d ∈ l, d < 10 := lowD_lt N
  have hof : Nat.ofDigits 10 l = N % 10 ^ 10 := ofDigits_low N 10
  set c := fun v => l.count v with hc
  have hc16 : ∀ v, c v < 16 := by
    intro v; have := List.count_le_length (a := v) (l := l); simp only [hc]; omega
  set H := packH c 10 with hH
  have hHv : ∀ v < 10, l.count v = nib H v := fun v hv => (nib_packH c hc16 10 v hv).symm
  have hRv : ∀ v, G.R.testBit v = true ↔ v ∈ l := by intro v; rw [hGR, testBit_orB10]
  have hcov : (cellCov G H || F.fb.any (fun E => Nat.beq E.H H && fbOK G.R G.l E)) = true := by
    have hpos : ∀ v ∈ valsOf G.R, 1 ≤ c v := by
      intro v hv
      simp only [valsOf, List.mem_filter, List.mem_range] at hv
      have : v ∈ l := (hRv v).mp hv.2
      exact List.count_pos_iff.mpr this
    have hzero : ∀ v, (fun v => G.R.testBit v) v = false → c v = 0 := by
      intro v hv
      simp only [hc]
      apply List.count_eq_zero.mpr
      intro hm; have := (hRv v).mpr hm; simp_all
    have hsum : ((valsOf G.R).map c).sum = 10 := by
      unfold valsOf
      rw [sum_filter_range _ c hzero 10, count_sum l hdig, hlen]
    have := enumH_spec _ (valsOf G.R) 10 0 c hen hpos hsum
    have hpk : ((valsOf G.R).map (fun v => c v <<< (4 * v))).sum = H := by
      unfold valsOf
      rw [sum_filter_range _ _ (fun v hv => by rw [hzero v hv]; simp) 10, hH]; rfl
    rwa [zero_add, hpk] at this
  obtain ⟨l', hl'⟩ := lowD_last N
  have hNsplit : N = Nat.ofDigits 10 l + 10 ^ 10 * q := by rw [hof]; exact (Nat.mod_add_div N _).symm
  rw [Bool.or_eq_true] at hcov
  rcases hcov with hcell | hfb
  · unfold cellCov at hcell
    rw [Bool.or_eq_true] at hcell
    rcases hcell with h0 | h1
    ·
      obtain ⟨B, hB, hcB⟩ := List.any_eq_true.mp h0
      have hBf := hf0 B hB
      obtain ⟨⟨⟨⟨hbB, hBl⟩, hBR⟩, hBf0⟩, hBT⟩ := hBf
      have hBl' : B.l = N / 10 ^ 9 % 10 := by rw [Nat.eq_of_beq_eq_true hBl, hGl]
      have hBf' : B.f = 0 := Nat.eq_of_beq_eq_true hBf0
      obtain ⟨T', hT', hTT⟩ := List.any_eq_true.mp hBT
      obtain ⟨M, out, hM, hMlt, hsum, hout, hol, hod⟩ := word_main B H l G.R hbB hcB
        ⟨T', hT', Nat.eq_of_beq_eq_true hTT⟩ hms hpcs hlen hdig hHv ⟨l', by rw [hBl', hl, hl']⟩
      refine ⟨M, hM, hMlt, ?_⟩
      have hNM : N + M = Nat.ofDigits 10 out + 10 ^ out.length * q := by
        rw [hBf', mul_zero, add_zero] at hsum; rw [hol]; linarith
      rw [hNM, digits_append_mul out q hod hq0]
      intro d hd
      have := hpand d hd
      rw [hdl] at this
      rcases List.mem_append.mp this with h | h
      · exact List.mem_append_left _ (hout d hd ((hRv d).mpr h))
      · exact List.mem_append_right _ h
    ·
      have hall := List.all_eq_true.mp h1
      obtain ⟨T, hTm, hTbit⟩ := prof_exists N G.R hN hpand hRv
      have hcv := hall T hTm
      unfold coverF1 at hcv
      obtain ⟨B, hB, hBb⟩ := List.any_eq_true.mp hcv
      rw [Bool.and_eq_true] at hBb
      obtain ⟨hBT, hcB⟩ := hBb
      obtain ⟨T', hT', hTT⟩ := List.any_eq_true.mp hBT
      have hBf := hf1 B hB
      obtain ⟨⟨⟨hbB, hBl⟩, hBR⟩, hBf1⟩ := hBf
      have hBl' : B.l = N / 10 ^ 9 % 10 := by rw [Nat.eq_of_beq_eq_true hBl, hGl]
      have hBf' : B.f = 1 := Nat.eq_of_beq_eq_true hBf1
      obtain ⟨M, out, hM, hMlt, hsum, hout, hol, hod⟩ := word_main B H l T hbB hcB
        ⟨T', hT', Nat.eq_of_beq_eq_true hTT⟩ hms hpcs hlen hdig hHv ⟨l', by rw [hBl', hl, hl']⟩
      refine ⟨M, hM, hMlt, ?_⟩
      have hNM : N + M = Nat.ofDigits 10 out + 10 ^ out.length * (q + 1) := by
        rw [hBf', mul_one] at hsum; rw [hol]; linarith
      rw [hNM, digits_append_mul out (q + 1) hod (by omega)]
      intro d hd
      by_cases hdq : d ∈ Nat.digits 10 (q + 1)
      · exact List.mem_append_right _ hdq
      · apply List.mem_append_left
        apply hout d hd
        have := hpand d hd
        rw [hdl] at this
        exact hTbit d hd hdq (List.mem_append.mp this)
  ·
    obtain ⟨E, hE, hEb⟩ := List.any_eq_true.mp hfb
    rw [Bool.and_eq_true] at hEb
    obtain ⟨hEH, hok⟩ := hEb
    have hEH' : E.H = H := Nat.eq_of_beq_eq_true hEH
    exact fb_cell N G.R G.l E hN hpand hRv hGl (by rw [hEH']; exact hHv) hok
def pairsOf (P : ℕ → ℕ → Bool) : List (ℕ × ℕ) :=
  (List.range 1024).flatMap (fun R => ((List.range 10).filter (fun l => P R l && R.testBit l)).map (fun l => (R, l)))
def keysOf (gs : List FGrp) : List (ℕ × ℕ) := gs.map (fun F => (F.G.R, F.G.l))
theorem scope_of_eq (P : ℕ → ℕ → Bool) (gs : List FGrp) (h : pairsOf P = keysOf gs)
    (R l : ℕ) (hR : R < 1024) (hl : l < 10) (hP : P R l = true) (hb : R.testBit l = true) :
    ∃ F ∈ gs, F.G.l = l ∧ F.G.R = R := by
  have hm : (R, l) ∈ pairsOf P := by
    unfold pairsOf
    rw [List.mem_flatMap]
    refine ⟨R, List.mem_range.mpr hR, ?_⟩
    rw [List.mem_map]
    refine ⟨l, ?_, rfl⟩
    rw [List.mem_filter]
    exact ⟨List.mem_range.mpr hl, by rw [hP, hb]; rfl⟩
  rw [h] at hm
  unfold keysOf at hm
  obtain ⟨F, hF, e⟩ := List.mem_map.mp hm
  simp only [Prod.mk.injEq] at e
  exact ⟨F, hF, e.2, e.1⟩
theorem leaf_list (gs : List FGrp) (hg : ∀ F ∈ gs, fChk F = true) (hms : msTab = true) (hpcs : pcsTab = true)
    (P : ℕ → ℕ → Bool) (hscope : pairsOf P = keysOf gs)
    (N : ℕ) (hN : 10 ^ 10 ≤ N) (hpand : ∀ d < 10, d ∈ Nat.digits 10 N)
    (hP : P (orB 10 (fun i => N / 10 ^ i % 10)) (N / 10 ^ 9 % 10) = true) :
    ∃ M, (∀ d < 10, d ∈ Nat.digits 10 M) ∧ M < 10 ^ 10 ∧ ∀ d < 10, d ∈ Nat.digits 10 (N + M) :=
  leaf_core gs hg hms hpcs N hN hpand
    (scope_of_eq P gs hscope _ _ (orB10_lt N) (Nat.mod_lt _ (by norm_num)) hP (lead_mem N))
end A2

namespace A2
def b0_0 : List Blk := [rbr 10 0 0 682 654820258320 0 0 0 0 1 59 0xa65fbd5034da0c691b0833b79ad6fcffd39ca85337eb54273a770249428d499b637dfbefd00e164e0544c941918538e02b3326fe241a2dd6a23d26c36b045c72ee455e61019f80c45193cc741564e4a3bc09fd10abab39236a906749f74c6814e831b26ecf5de1b00c60cd0c7d3f8f7ce5f033524b565fa384123e28a82efeb277d1dbcd89b0e96b1575c9baf02654f0dac080fc9d726eea6db05407647b83716 0 1023 0]
def k0_0 : b0_0.all bChk = true := by decide +kernel
def g0 : FGrp := ⟨⟨0, 1023, [b0_0].flatten, [].flatten⟩,
 []⟩
def m0 : fMeta g0 = true := by decide +kernel
theorem c0 : fChk g0 = true := fChk_of2 g0 [b0_0] [] rfl rfl m0
  (show ∀ c ∈ [b0_0], c.all bChk = true from List.forall_mem_cons.2 ⟨k0_0, List.forall_mem_nil _⟩)
def b1_0 : List Blk := [rbr 10 0 0 684 654820258305 0 0 0 0 1 62 0x203e4995d44c7e44f8bb4361b3ec72efcb38fe0d2c9cffc8d370ade0e5e5896e0598a0d72b1c749017575f863f7490814c5262801485630fdf8830a52dbb879290cb28ac998d8489e9af0369cd240040f2f21c57e4b6b16412b0807fe160681fd2543b5a2ac18e7e35c03dde063a332ac3123044d35fec5bdb4791ddc429d526368c69542f21e0b8390edc5413ffa319c308fd92996724b65ddc5a2cdb5c11a66a605d725975c63310 1 1023 0]
def k1_0 : b1_0.all bChk = true := by decide +kernel
def g1 : FGrp := ⟨⟨1, 1023, [b1_0].flatten, [].flatten⟩,
 []⟩
def m1 : fMeta g1 = true := by decide +kernel
theorem c1 : fChk g1 = true := fChk_of2 g1 [b1_0] [] rfl rfl m1
  (show ∀ c ∈ [b1_0], c.all bChk = true from List.forall_mem_cons.2 ⟨k1_0, List.forall_mem_nil _⟩)
def b2_0 : List Blk := [rbr 10 0 0 684 654820258050 0 0 0 0 1 65 0x4e6c099b93591774a6838c1da091a3cb2c7cc261a1f536873968879ae04230a039e38c662b206b3d31d5ac65c4df3e8591514a7e01b83b0955fd81301f9eb99ac78dc41d5ca792c19669cef38a3b7a7e16812c1a1f224e7b1acd53135ff69537e823f455a554cf20a740f21c08038c202ab276cda66ca5332caef662ef5d2fd382234522ecc61bfacb9287a5608db3e5183e9c2465635749878eef908163dc65b1ecee2fe077b0d2cb21af8818f9974f0f 2 1023 0]
def k2_0 : b2_0.all bChk = true := by decide +kernel
def g2 : FGrp := ⟨⟨2, 1023, [b2_0].flatten, [].flatten⟩,
 []⟩
def m2 : fMeta g2 = true := by decide +kernel
theorem c2 : fChk g2 = true := fChk_of2 g2 [b2_0] [] rfl rfl m2
  (show ∀ c ∈ [b2_0], c.all bChk = true from List.forall_mem_cons.2 ⟨k2_0, List.forall_mem_nil _⟩)
def b3_0 : List Blk := [rbr 10 0 0 692 654820253955 0 0 0 0 1 60 0x28cc5e4e7db2e318f3c107bcb1e84a031abb891b9ebf65de37d9e823d369d8bf87e9d6ba2892c81f646e078eecf48dd1db93ae9e9b6c7c36fac9052aa0c0ebfa6f4da9ee915b0005ef2f415b0a9f9eca2870f06fc75f721e428526d67be2be1ca6c7ed4eee7474cc6657a2b56d278424e551f600c7c93d1998de211993c9c6a5ba784a23cce1adccb5c677294814bb765bd78e58d73ab366756befe6e9ba628cc7c3015 3 1023 0]
def k3_0 : b3_0.all bChk = true := by decide +kernel
def g3 : FGrp := ⟨⟨3, 1023, [b3_0].flatten, [].flatten⟩,
 []⟩
def m3 : fMeta g3 = true := by decide +kernel
theorem c3 : fChk g3 = true := fChk_of2 g3 [b3_0] [] rfl rfl m3
  (show ∀ c ∈ [b3_0], c.all bChk = true from List.forall_mem_cons.2 ⟨k3_0, List.forall_mem_nil _⟩)
def b4_0 : List Blk := [rbr 10 0 0 692 654820188420 0 0 0 0 1 59 0xc48a925006339b9108d01e78d80c873617b2f0a4042504a8b069f52c9caa9955437d8c94787ebaa58e9408bb18ec214398c0afdf2220c12454696df1b1a4de3a6b3f6a424dcb5f512f4363c91646b3bc29b132fc0b95986f2d2ff4244d5282b473d3bc80a14a29ed6fcbd38483bd91bb8684b55d154d160ee4b98af08003ce3537b70802cb417beef125b976e6f2d7fdb39175e097f5610e7d50cc057d82a14bb 4 1023 0]
def k4_0 : b4_0.all bChk = true := by decide +kernel
def g4 : FGrp := ⟨⟨4, 1023, [b4_0].flatten, [].flatten⟩,
 []⟩
def m4 : fMeta g4 = true := by decide +kernel
theorem c4 : fChk g4 = true := fChk_of2 g4 [b4_0] [] rfl rfl m4
  (show ∀ c ∈ [b4_0], c.all bChk = true from List.forall_mem_cons.2 ⟨k4_0, List.forall_mem_nil _⟩)
def b5_0 : List Blk := [rbr 10 0 0 724 654819139845 0 0 0 0 1 61 0x8721c41725eb7c514c9b5c1b0877ad39eb2db9c1771248320a006da3af3cf1f22215354e7099bcc0a889e7cfba7c4901d17f6f9d1643e6cb5e388f49beb2041db68f0ef86277a34acf2f0bd8200be2475fc7013a743de2c316342340861cdbf096788ae457cf03950b9259e3c759c49372bca2d74e5697db392e6cf62ab164b62f96c9d55eca7c21fdd62df9bd484b5bcfe4e3ee9795860e9e775c58c9ad295f886b895d67af 5 1023 0]
def k5_0 : b5_0.all bChk = true := by decide +kernel
def g5 : FGrp := ⟨⟨5, 1023, [b5_0].flatten, [].flatten⟩,
 []⟩
def m5 : fMeta g5 = true := by decide +kernel
theorem c5 : fChk g5 = true := fChk_of2 g5 [b5_0] [] rfl rfl m5
  (show ∀ c ∈ [b5_0], c.all bChk = true from List.forall_mem_cons.2 ⟨k5_0, List.forall_mem_nil _⟩)
def b6_0 : List Blk := [rbr 10 0 0 724 654802362630 0 0 0 0 1 58 0x3eb0231e70b172bb6992fcc3bbfc75a48e8e373bdafe492f1d119926e879c0e66a753610689d74e696ddff40d7cd784b6d8adf5bdcae34be041a299615f39bddbbee9b70e539bdbc246148a8af730317a9225840170adf94842d55e9a0ea618e1a781c9f59c31bf02610746bf996f4a864a276134da6f8a39311e65cae5ecb247f089fdd99b6dad8d3112971d27eb9de7ed7e1ac23f132674c80b471f61c 6 1023 0]
def k6_0 : b6_0.all bChk = true := by decide +kernel
def g6 : FGrp := ⟨⟨6, 1023, [b6_0].flatten, [].flatten⟩,
 []⟩
def m6 : fMeta g6 = true := by decide +kernel
theorem c6 : fChk g6 = true := fChk_of2 g6 [b6_0] [] rfl rfl m6
  (show ∀ c ∈ [b6_0], c.all bChk = true from List.forall_mem_cons.2 ⟨k6_0, List.forall_mem_nil _⟩)
def b7_0 : List Blk := [rbr 10 0 0 824 654533927175 0 0 0 0 1 61 0x12940451844b4835d900acc7a9445ba8a40c842aeb3fc059a98af63c6986d066faf7cae08d557fa20590ac9520a885b60106377c187717104c8e12063b9eb9d351083e4329edd51ff83aabd088fbafc97741c4f68dd816af8974d3f49c0bbfde802f4539e1d92bf0990accff19561bfb307f8aa4017e1425d18ec5e69232dd89ff4d3931b6232c3c10206cc0ccac3492302634b5143b9a6be34356b57ca4c6bbc009c7397b89 7 1023 0]
def k7_0 : b7_0.all bChk = true := by decide +kernel
def g7 : FGrp := ⟨⟨7, 1023, [b7_0].flatten, [].flatten⟩,
 []⟩
def m7 : fMeta g7 = true := by decide +kernel
theorem c7 : fChk g7 = true := fChk_of2 g7 [b7_0] [] rfl rfl m7
  (show ∀ c ∈ [b7_0], c.all bChk = true from List.forall_mem_cons.2 ⟨k7_0, List.forall_mem_nil _⟩)
def b8_0 : List Blk := [rbr 10 0 0 625 650238959880 0 0 0 0 524286 259 0x1962aaaea639664d8a8cd1df6d805acf4fb25800bbf47a8ca62710bd07cf853d21a134a8d1d2d064ac19179c09139bbbaa9d732ee4e561e7d3b211cfc5747147988cb51f9ef6bcf7728203d76420de6484d61a488787e10f31efa9dfad72c8a9c687e2832f1580b184f95fe13b3d7b30fe2ef5cd3c4134713a83d847db45e02cc0900634bde935b8e86e5874ad65f7afdc468df77d0047409f82598746c5e5e2fea633224ed87eb37ec582cd023b1de1e31e1dd7a9620bb55f7c5d5e4d2969b07a4675649d83ab31fa69cb458c8cf7eb369a36e37186c136ac598a31dc8430782c40d946c46198118e462175ab67822fd12bf55bd73744b5273bb1d27436acbe9ac804dadbb4cb1e65c0873bb9921f0b5bec0420697d54facf5da7e59990a5abb4ff21796cd0115b8e81e177501ac918cc8a894394c756dc34f0be2cc95fb959e0a3fc469e7a7c3a7982b3ef87ccc4a2431434ff6a7a2cb286d8ff538bce5e60acda95c1283236371891c121c7e67c19c787a70aa31793cca52817b9b0646c32146e5e9e0ceb90659a5aa63f78204412b2df4b69b87200b95e9c8ca7b9e3a2a870cacd1746dbe3a4268dff987d5a3827a2f8cf91b7da46a3bda63e817562a9693bf82a6a7bb790a638bb239953bbe2963f1cb0cf01e8235aac4668f4d5b8078ad1060703caa1d684c35b7739e24222397709ae6af8ae8c8ecb8dd15cc793dfdb20c0ddb671b7bac3d9f96941e37ab042824bddaf06684c607c788b5d517927dafc5a7b6e8c79635ec08243641fd30527b054e23ca9d34acf254c57b125989dcfe00111dfd0886cda819040d7f209ac9c26a4b51b6856a2051dbb365552176ce3d9751f76747546aa2324ef19ce90838c84497f796a4ecb24e66895973a0e404c1b3c14cc2343c9f812c917ae44fbe1e572e36a8851bf630ab95c9c047d67f730fdf6bc32226835c0095c187d695ebe30e716c6fbefc5c93c5661476089af8d5c6ee 8 1023 1]
def k8_0 : b8_0.all bChk = true := by decide +kernel
def g8 : FGrp := ⟨⟨8, 1023, [].flatten, [b8_0].flatten⟩,
 []⟩
def m8 : fMeta g8 = true := by decide +kernel
theorem c8 : fChk g8 = true := fChk_of2 g8 [] [b8_0] rfl rfl m8
  (show ∀ c ∈ [b8_0], c.all bChk = true from List.forall_mem_cons.2 ⟨k8_0, List.forall_mem_nil _⟩)
def b9_0 : List Blk := [rbr 10 0 0 625 581519483145 0 0 0 0 524286 254 0x210626102d1dd289381ff587d5d889afc0b3e78b9df2a1aaf9c01554117d1667f59b92b87fb758f54f6e77617262acfa799ddb396800b59bdbc6bc18340ff3af563f5f619651a9c62fc40253e3dab85345d77049e97f2c395d5c1227d8b3750e910ec7e8e7d965f625c4705d574fa068505daffda92a88f3c389a4a8613ab52753119424d364efe0e564f1433dad7f97ff75b448ee0626cce54b34f86311c39b39af4bbd583b49f312894cc3bd6e16a161c25dac5699d3647efac9550e04f5c947f0d213d90fdd2c0c32453c7fd745eff103ac1eeef47ad735e955360471d0cbbcc7a2f9ca930abf2223273c55e2cc983d501accbcd7d1589517307b94a1f06bdf3ae4424a4fc12d40db9db976dde4e0227fad68044fb3a140c526b296c0ae44176d84b65037b4d1b6ac89548ba15d73a1b77acaa588b03f2cc6bb10c4322b923c6a9325988f82bc0e057d179d7560a092cc951baf37c3eadd9f9e00794802a01bef0d2d744db30a722ab9f3957d78d8795a1a6911422059ccd60e59b229fc1678c432737966898a68ced66d477bdf13e19cb5831d9df33f506ec5d81bddd6d561ffacc4fdc35bb7236c6ee92e3564f8eeba920e8b92a509591d5fec965cad566fbfdd484422e19d68e2318ade2fbe1253d5c7bc7b5909e6fa8200e514c9ac5a3dddd699a9aaf117e4f4fbeb66f39c4a699e12a074859b37ccda92bb2340f0946d4e970a6ac34f31baaeac578dc01fffee0e6a6e6568056a0d690638be1033c60d014c20a760f99a54641831a3a231d2248c0204f5089a7950fca8462ed79bcfc54d6eb1952e55b5972fa1a6ac2df41773a7efadc29dc1b825c1006d93df8036920fde512041d4b9279c431bb1dd2e817fc3bfc29527da5319bc5253dc121c29ccb020eef8ad892bf8eb9918ac50cb69d8fad7bdf9f55379d5000d79174612154a7b7ad96d22498df98d17c4e80e39370e0b000e 9 1023 1]
def k9_0 : b9_0.all bChk = true := by decide +kernel
def g9 : FGrp := ⟨⟨9, 1023, [].flatten, [b9_0].flatten⟩,
 []⟩
def m9 : fMeta g9 = true := by decide +kernel
theorem c9 : fChk g9 = true := fChk_of2 g9 [] [b9_0] rfl rfl m9
  (show ∀ c ∈ [b9_0], c.all bChk = true from List.forall_mem_cons.2 ⟨k9_0, List.forall_mem_nil _⟩)
def gs : List FGrp := [g0, g1, g2, g3, g4, g5, g6, g7, g8, g9]
set_option maxRecDepth 100000 in
theorem gs_ok : ∀ F ∈ gs, fChk F = true := List.forall_mem_cons.2 ⟨c0, List.forall_mem_cons.2 ⟨c1, List.forall_mem_cons.2 ⟨c2, List.forall_mem_cons.2 ⟨c3, List.forall_mem_cons.2 ⟨c4, List.forall_mem_cons.2 ⟨c5, List.forall_mem_cons.2 ⟨c6, List.forall_mem_cons.2 ⟨c7, List.forall_mem_cons.2 ⟨c8, List.forall_mem_cons.2 ⟨c9, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
def mst : msTab = true := by decide +kernel
def pct : pcsTab = true := by decide +kernel
def scopeP (R l : ℕ) : Bool := decide (10 ≤ pcntN 10 R)
def scopeOK : pairsOf scopeP = keysOf gs := by decide +kernel
end A2

theorem OMA.solution : OMA.R_oeis_a292570_R1_H2_R2_H4_R1.H4 := by
  intro N hN _ hp hDomain
  let R := A2.orB 10 (fun i => N / 10 ^ i % 10)
  let l := N / 10 ^ 9 % 10
  simp only [A2.card_image_eq, A2.mem_image_iff] at hDomain
  change (10 ≤ A2.pcntN 10 R) at hDomain
  have hP : A2.scopeP R l = true := by
    simpa only [A2.scopeP, decide_eq_true_eq] using hDomain
  exact A2.leaf_list A2.gs A2.gs_ok A2.mst A2.pct A2.scopeP A2.scopeOK N hN hp hP

