import OMAStatements.S_oeis_a104310


namespace RS

/-- byte-spaced encoding of a finite set of naturals -/
def enc (s : Finset ℕ) : ℕ := ∑ i ∈ s, 256 ^ i

theorem enc_empty : enc ∅ = 0 := by simp [enc]

theorem enc_insert {a : ℕ} {s : Finset ℕ} (h : a ∉ s) : enc (insert a s) = 256 ^ a + enc s := by
  simp [enc, Finset.sum_insert h]

theorem enc_eq_zero {s : Finset ℕ} : enc s = 0 ↔ s = ∅ := by
  constructor
  · intro h
    by_contra hne
    obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.mpr hne
    have : 256 ^ a ≤ enc s := Finset.single_le_sum (f := fun i => 256 ^ i) (fun _ _ => Nat.zero_le _) ha
    have : 0 < 256 ^ a := by positivity
    omega
  · rintro rfl; exact enc_empty

theorem enc_lt {n : ℕ} {s : Finset ℕ} (h : ∀ x ∈ s, x < n) : enc s < 256 ^ n := by
  induction n generalizing s with
  | zero =>
    have : s = ∅ := Finset.eq_empty_of_forall_notMem (fun x hx => by have := h x hx; omega)
    subst this; simp [enc]
  | succ n ih =>
    have h1 : enc (s.erase n) < 256 ^ n := ih (fun x hx => by
      have := h x (Finset.mem_of_mem_erase hx); have := Finset.ne_of_mem_erase hx; omega)
    by_cases hn : n ∈ s
    · have : enc s = 256 ^ n + enc (s.erase n) := by
        rw [← enc_insert (Finset.notMem_erase n s), Finset.insert_erase hn]
      rw [this, pow_succ]; omega
    · rw [Finset.erase_eq_of_notMem hn] at h1
      rw [pow_succ]; omega

theorem enc_testBit (s : Finset ℕ) (j : ℕ) : (enc s).testBit j = decide (8 ∣ j ∧ j / 8 ∈ s) := by
  induction s using Finset.induction_on_max generalizing j with
  | empty => simp [enc_empty]
  | insert a s hlt ih =>
    have hnot : a ∉ s := fun h => lt_irrefl _ (hlt a h)
    have hx : enc s < 2 ^ (8 * a) := by
      have := enc_lt hlt; rwa [show (256 : ℕ) = 2 ^ 8 by norm_num, ← pow_mul] at this
    rw [enc_insert hnot, show (256 : ℕ) ^ a = 2 ^ (8 * a) by rw [show (256 : ℕ) = 2 ^ 8 by norm_num, ← pow_mul]]
    rcases lt_trichotomy j (8 * a) with hj | hj | hj
    · rw [Nat.testBit_two_pow_add_gt hj, ih]
      have : j / 8 ≠ a := by omega
      simp [Finset.mem_insert, this]
    · subst hj
      rw [Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hx]
      simp
    · have hlt2 : 2 ^ (8 * a) + enc s < 2 ^ j := by
        have : 2 ^ (8 * a + 1) ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) (by omega)
        rw [pow_succ] at this; omega
      rw [Nat.testBit_lt_two_pow hlt2]
      have h1 : ¬ (8 ∣ j ∧ j / 8 ∈ insert a s) := by
        rintro ⟨hd, hm⟩
        rcases Finset.mem_insert.mp hm with h | h
        · omega
        · have := hlt _ h; omega
      exact (decide_eq_false h1).symm

theorem enc_lor (s t : Finset ℕ) : Nat.lor (enc s) (enc t) = enc (s ∪ t) := by
  apply Nat.eq_of_testBit_eq; intro j
  show (enc s ||| enc t).testBit j = _
  rw [Nat.testBit_or, enc_testBit, enc_testBit, enc_testBit]
  by_cases h8 : 8 ∣ j <;> by_cases h1 : j / 8 ∈ s <;> by_cases h2 : j / 8 ∈ t <;> simp [h8, h1, h2]

theorem enc_land (s t : Finset ℕ) : Nat.land (enc s) (enc t) = enc (s ∩ t) := by
  apply Nat.eq_of_testBit_eq; intro j
  show (enc s &&& enc t).testBit j = _
  rw [Nat.testBit_and, enc_testBit, enc_testBit, enc_testBit]
  by_cases h8 : 8 ∣ j <;> by_cases h1 : j / 8 ∈ s <;> by_cases h2 : j / 8 ∈ t <;> simp [h8, h1, h2]

theorem enc_xor (s t : Finset ℕ) (h : t ⊆ s) : Nat.xor (enc s) (enc t) = enc (s \ t) := by
  apply Nat.eq_of_testBit_eq; intro j
  show (enc s ^^^ enc t).testBit j = _
  rw [Nat.testBit_xor, enc_testBit, enc_testBit, enc_testBit]
  by_cases h8 : 8 ∣ j <;> by_cases h1 : j / 8 ∈ s <;> by_cases h2 : j / 8 ∈ t <;>
    simp [h8, h1, h2]
  exact h1 (h h2)

theorem enc_mul (s : Finset ℕ) (c : ℕ) : Nat.mul (enc s) (256 ^ c) = enc (s.image (· + c)) := by
  show enc s * 256 ^ c = _
  unfold enc
  rw [Finset.sum_image (fun x _ y _ h => by simpa using h), Finset.sum_mul]
  exact Finset.sum_congr rfl (fun i _ => (pow_add 256 i c).symm)

theorem enc_div (s : Finset ℕ) (c : ℕ) :
    Nat.div (enc s) (256 ^ c) = enc ((s.filter (c ≤ ·)).image (· - c)) := by
  show enc s / 256 ^ c = _
  apply Nat.eq_of_testBit_eq; intro j
  rw [show (256 : ℕ) ^ c = 2 ^ (8 * c) by rw [show (256 : ℕ) = 2 ^ 8 by norm_num, ← pow_mul],
    ← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight, enc_testBit, enc_testBit]
  congr 1
  apply propext
  constructor
  · rintro ⟨hd, hm⟩
    refine ⟨by omega, Finset.mem_image.mpr ⟨(8 * c + j) / 8, Finset.mem_filter.mpr ⟨hm, by omega⟩, by omega⟩⟩
  · rintro ⟨hd, hm⟩
    obtain ⟨i, hi, hij⟩ := Finset.mem_image.mp hm
    obtain ⟨his, hci⟩ := Finset.mem_filter.mp hi
    refine ⟨by omega, ?_⟩
    have : (8 * c + j) / 8 = i := by omega
    rw [this]; exact his

theorem enc_mod (s : Finset ℕ) : Nat.mod (enc s) 255 = s.card % 255 := by
  show enc s % 255 = _
  induction s using Finset.induction_on with
  | empty => simp [enc_empty]
  | insert a s ha ih =>
    rw [enc_insert ha, Finset.card_insert_of_notMem ha, Nat.add_mod, ih, Nat.pow_mod]
    norm_num
    omega

theorem enc_gcd {s : Finset ℕ} (hs : s.Nonempty) {K : ℕ} (hK : ∀ x ∈ s, 8 * x < K) :
    Nat.gcd (enc s) (2 ^ K) = 256 ^ (s.min' hs) := by
  have hmem : s.min' hs ∈ s := Finset.min'_mem s hs
  have hmin : ∀ i ∈ s, s.min' hs ≤ i := fun i hi => Finset.min'_le s i hi
  generalize s.min' hs = a at hmem hmin ⊢
  have h1 : enc s = 256 ^ a + enc (s.erase a) := by
    rw [← enc_insert (Finset.notMem_erase a s), Finset.insert_erase hmem]
  have h2 : 256 ^ (a + 1) ∣ enc (s.erase a) := by
    apply Finset.dvd_sum
    intro i hi
    have hia : i ≠ a := Finset.ne_of_mem_erase hi
    have := hmin i (Finset.mem_of_mem_erase hi)
    exact pow_dvd_pow 256 (by omega)
  obtain ⟨m, hm⟩ := h2
  have h256 : (256 : ℕ) ^ a = 2 ^ (8 * a) := by
    rw [show (256 : ℕ) = 2 ^ 8 by norm_num, ← pow_mul]
  have h3 : enc s = 2 ^ (8 * a) * (1 + 256 * m) := by
    rw [h1, hm, pow_succ, h256]; ring
  have h4 : 2 ^ K = 2 ^ (8 * a) * 2 ^ (K - 8 * a) := by
    rw [← pow_add]; congr 1; have := hK a hmem; omega
  have hc : Nat.gcd (1 + 256 * m) (2 ^ (K - 8 * a)) = 1 := by
    apply Nat.Coprime.pow_right
    exact ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (by omega)).symm
  rw [h3, h4, Nat.gcd_mul_left, hc, mul_one, h256]

/-- base-256 digit -/
def dg (x i : ℕ) : ℕ := x / 256 ^ i % 256

theorem dg_lt (x i : ℕ) : dg x i < 256 := Nat.mod_lt _ (by norm_num)

theorem dg_succ (x i : ℕ) : dg x (i + 1) = dg (x / 256) i := by
  unfold dg; rw [pow_succ, mul_comm (256 ^ i) 256, ← Nat.div_div_eq_div_mul]

theorem dg_add (x y : ℕ) (h : ∀ i, dg x i + dg y i < 256) (i : ℕ) :
    dg (x + y) i = dg x i + dg y i := by
  induction i generalizing x y with
  | zero =>
    have := h 0
    simp only [dg, pow_zero, Nat.div_one] at this ⊢
    omega
  | succ i ih =>
    have h0 := h 0
    simp only [dg, pow_zero, Nat.div_one] at h0
    rw [dg_succ, dg_succ, dg_succ]
    have : (x + y) / 256 = x / 256 + y / 256 := by omega
    rw [this]
    apply ih
    intro j
    have := h (j + 1)
    rwa [dg_succ, dg_succ] at this

theorem dg_pow_mul (a y i : ℕ) : dg (256 ^ a * y) i = if a ≤ i then dg y (i - a) else 0 := by
  unfold dg
  split_ifs with h
  · have : 256 ^ i = 256 ^ a * 256 ^ (i - a) := by rw [← pow_add]; congr 1; omega
    rw [this, Nat.mul_div_mul_left _ _ (by positivity)]
  · push_neg at h
    have : 256 ^ a = 256 ^ i * (256 * 256 ^ (a - i - 1)) := by
      rw [← pow_succ', ← pow_add]; congr 1; omega
    rw [this, mul_assoc, Nat.mul_div_cancel_left _ (by positivity), mul_assoc, Nat.mul_mod_right]

theorem enc_mod256 (t : Finset ℕ) : enc t % 256 = if 0 ∈ t then 1 else 0 := by
  apply Nat.eq_of_testBit_eq; intro j
  rw [show (256 : ℕ) = 2 ^ 8 by norm_num, Nat.testBit_mod_two_pow, enc_testBit]
  by_cases hj : j = 0
  · subst hj
    by_cases h : 0 ∈ t <;> simp [h]
  · have h1 : (1 : ℕ).testBit j = false := Nat.testBit_lt_two_pow (Nat.one_lt_two_pow hj)
    have h2 : ¬ (j < 8 ∧ 8 ∣ j) := by omega
    by_cases h : 0 ∈ t
    · simp only [h, if_true, h1]
      by_cases h3 : j < 8 <;> by_cases h4 : 8 ∣ j <;> simp [h3, h4] <;> omega
    · simp only [h, if_false, Nat.zero_testBit]
      by_cases h3 : j < 8 <;> by_cases h4 : 8 ∣ j <;> simp [h3, h4] <;> omega

theorem dg_enc (s : Finset ℕ) (i : ℕ) : dg (enc s) i = if i ∈ s then 1 else 0 := by
  have h := enc_div s i
  have h' : enc s / 256 ^ i = enc ((s.filter (i ≤ ·)).image (· - i)) := h
  unfold dg
  rw [h', enc_mod256]
  have : (0 ∈ (s.filter (i ≤ ·)).image (· - i)) ↔ i ∈ s := by
    constructor
    · intro h0
      obtain ⟨x, hx, hx0⟩ := Finset.mem_image.mp h0
      obtain ⟨hxs, hix⟩ := Finset.mem_filter.mp hx
      have : x = i := by omega
      rwa [← this]
    · intro hi
      exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨hi, le_refl _⟩, by simp⟩
  simp only [this]

theorem dg_div (x c i : ℕ) : dg (x / 256 ^ c) i = dg x (i + c) := by
  unfold dg; rw [Nat.div_div_eq_div_mul, ← pow_add, add_comm]

theorem dg_small (c j : ℕ) (hc : c < 256) : dg c j = if j = 0 then c else 0 := by
  unfold dg
  split_ifs with h
  · subst h; simp; omega
  · have h1 : (256 : ℕ) ^ 1 ≤ 256 ^ j := Nat.pow_le_pow_right (by norm_num) (by omega)
    have : c / 256 ^ j = 0 := Nat.div_eq_of_lt (by omega)
    rw [this]

theorem dg_conv (s t : Finset ℕ) (hs : s.card < 255) (i : ℕ) :
    dg (enc s * enc t) i = (s.filter (fun a => a ≤ i ∧ i - a ∈ t)).card := by
  induction s using Finset.induction_on generalizing i with
  | empty => simp [enc_empty, dg]
  | insert a s ha ih =>
    have hc : s.card < 254 := by rw [Finset.card_insert_of_notMem ha] at hs; omega
    have ih' : ∀ j, dg (enc s * enc t) j = (s.filter (fun a => a ≤ j ∧ j - a ∈ t)).card :=
      fun j => ih (by omega) j
    have hle : ∀ j, (s.filter (fun a => a ≤ j ∧ j - a ∈ t)).card ≤ s.card := fun j => Finset.card_filter_le _ _
    have hnc : ∀ j, dg (256 ^ a * enc t) j + dg (enc s * enc t) j < 256 := by
      intro j
      rw [dg_pow_mul, ih', dg_enc]
      have := hle j
      split_ifs <;> omega
    rw [enc_insert ha, add_mul, dg_add _ _ hnc i, dg_pow_mul, ih', dg_enc, Finset.filter_insert]
    have hna : a ∉ s.filter (fun a => a ≤ i ∧ i - a ∈ t) := fun h => ha (Finset.mem_of_mem_filter _ h)
    by_cases h1 : a ≤ i
    · by_cases h2 : i - a ∈ t
      · simp [h1, h2, Finset.card_insert_of_notMem hna]; omega
      · simp [h1, h2]
    · simp [h1]

theorem dg_mul_enc (c : ℕ) (hc : c < 256) (s : Finset ℕ) (i : ℕ) :
    dg (c * enc s) i = if i ∈ s then c else 0 := by
  induction s using Finset.induction_on generalizing i with
  | empty => simp [enc_empty, dg]
  | insert a s ha ih =>
    have hnc : ∀ j, dg (256 ^ a * c) j + dg (c * enc s) j < 256 := by
      intro j
      rw [dg_pow_mul, ih]
      by_cases h1 : a ≤ j
      · rw [if_pos h1, dg_small c _ hc]
        by_cases h2 : j - a = 0
        · have : j = a := by omega
          subst this; simp [ha]; omega
        · simp [h2]; split_ifs <;> omega
      · simp [h1]; split_ifs <;> omega
    rw [enc_insert ha, mul_add, mul_comm c (256 ^ a), dg_add _ _ hnc i, dg_pow_mul, ih]
    by_cases h1 : a ≤ i
    · rw [if_pos h1, dg_small c _ hc]
      by_cases h2 : i - a = 0
      · have : i = a := by omega
        subst this; simp [ha]
      · have : i ≠ a := by omega
        simp [h2, this]
    · have : i ≠ a := by omega
      simp [h1, this]

theorem shr7_testBit (x p : ℕ) : (Nat.shiftRight x 7).testBit (8 * p) = decide (128 ≤ dg x p) := by
  show (x >>> 7).testBit (8 * p) = _
  rw [Nat.testBit_shiftRight, Nat.testBit_eq_decide_div_mod_eq]
  have : x / 2 ^ (7 + 8 * p) = x / 256 ^ p / 128 := by
    rw [Nat.div_div_eq_div_mul, pow_add, show (256 : ℕ) ^ p = 2 ^ (8 * p) by
      rw [show (256 : ℕ) = 2 ^ 8 by norm_num, ← pow_mul]]
    norm_num [mul_comm]
  rw [this]
  unfold dg
  congr 1
  apply propext
  omega

theorem enc_thr (X : ℕ) (al : Finset ℕ) :
    Nat.land (Nat.shiftRight X 7) (enc al) = enc (al.filter (fun p => 128 ≤ dg X p)) := by
  apply Nat.eq_of_testBit_eq; intro j
  show (Nat.shiftRight X 7 &&& enc al).testBit j = _
  rw [Nat.testBit_and, enc_testBit, enc_testBit]
  by_cases h8 : 8 ∣ j
  · obtain ⟨p, rfl⟩ := h8
    rw [shr7_testBit]
    have : 8 * p / 8 = p := by omega
    rw [this]
    by_cases h1 : 128 ≤ dg X p <;> by_cases h2 : p ∈ al <;> simp [h1, h2, Finset.mem_filter]
  · simp [h8]

/-! ### Difference sets -/

/-- signed differences of `m`, shifted by 81 -/
def sdm (m : Finset ℕ) : Finset ℕ := m.offDiag.image (fun p => 81 + p.1 - p.2)

def fullS : Finset ℕ := (Finset.range 163).erase 81

theorem mem_sdm {m : Finset ℕ} {v : ℕ} :
    v ∈ sdm m ↔ ∃ a ∈ m, ∃ b ∈ m, a ≠ b ∧ 81 + a - b = v := by
  simp only [sdm, Finset.mem_image, Finset.mem_offDiag, Prod.exists]
  constructor
  · rintro ⟨a, b, ⟨ha, hb, hab⟩, rfl⟩; exact ⟨a, ha, b, hb, hab, rfl⟩
  · rintro ⟨a, ha, b, hb, hab, rfl⟩; exact ⟨a, b, ⟨ha, hb, hab⟩, rfl⟩

theorem mem_fullS {v : ℕ} : v ∈ fullS ↔ v ≤ 162 ∧ v ≠ 81 := by
  simp only [fullS, Finset.mem_erase, Finset.mem_range]; omega

theorem fullS_card : fullS.card = 162 := by
  rw [fullS, Finset.card_erase_of_mem (by simp), Finset.card_range]

theorem sdm_sub_full {m : Finset ℕ} (hm : ∀ x ∈ m, x ≤ 81) : sdm m ⊆ fullS := by
  intro v hv
  obtain ⟨a, ha, b, hb, hab, rfl⟩ := mem_sdm.mp hv
  have := hm a ha; have := hm b hb
  exact mem_fullS.mpr ⟨by omega, by omega⟩

theorem sdm_mono {m R : Finset ℕ} (h : m ⊆ R) : sdm m ⊆ sdm R := by
  intro v hv
  obtain ⟨a, ha, b, hb, hab, rfl⟩ := mem_sdm.mp hv
  exact mem_sdm.mpr ⟨a, h ha, b, h hb, hab, rfl⟩

theorem sdm_symm {m : Finset ℕ} (hm : ∀ x ∈ m, x ≤ 81) {v : ℕ} (hv : v ∈ sdm m) :
    162 - v ∈ sdm m := by
  obtain ⟨a, ha, b, hb, hab, rfl⟩ := mem_sdm.mp hv
  have := hm a ha; have := hm b hb
  exact mem_sdm.mpr ⟨b, hb, a, ha, hab.symm, by omega⟩

theorem sdm_insert {m : Finset ℕ} (hm : ∀ x ∈ m, x ≤ 81) {p : ℕ} (hp : p ∉ m) (hp81 : p ≤ 81) :
    sdm (insert p m) = sdm m ∪ m.image (· + (81 - p)) ∪ (m.image (81 - ·)).image (· + p) := by
  ext v
  simp only [mem_sdm, Finset.mem_union, Finset.mem_image, Finset.mem_insert]
  constructor
  · rintro ⟨a, ha, b, hb, hab, rfl⟩
    rcases ha with ha | ha <;> rcases hb with hb | hb
    · exact absurd (ha.trans hb.symm) hab
    · right; refine ⟨81 - b, ⟨b, hb, rfl⟩, ?_⟩
      have := hm b hb; omega
    · left; right; refine ⟨a, ha, ?_⟩
      have := hm a ha; omega
    · left; left; exact ⟨a, ha, b, hb, hab, rfl⟩
  · rintro ((⟨a, ha, b, hb, hab, rfl⟩ | ⟨a, ha, rfl⟩) | ⟨c, ⟨b, hb, rfl⟩, rfl⟩)
    · exact ⟨a, Or.inr ha, b, Or.inr hb, hab, rfl⟩
    · refine ⟨a, Or.inr ha, p, Or.inl rfl, fun h => hp (h ▸ ha), ?_⟩
      have := hm a ha; omega
    · refine ⟨p, Or.inl rfl, b, Or.inr hb, fun h => hp (h ▸ hb), ?_⟩
      have := hm b hb; omega

/-- a complete ruler of length 81 with at most 15 marks, in the form the search uses -/
structure Good (R : Finset ℕ) : Prop where
  le : ∀ x ∈ R, x ≤ 81
  card : R.card ≤ 15
  full : fullS ⊆ sdm R

theorem budget {R m : Finset ℕ} (hR : Good R) (h : m ⊆ R) :
    m.offDiag.card ≤ 48 + (sdm m).card := by
  have h1 : 162 ≤ (sdm R).card := by rw [← fullS_card]; exact Finset.card_le_card hR.full
  have h2 : sdm R ⊆ sdm m ∪ (R.offDiag \ m.offDiag).image (fun p => 81 + p.1 - p.2) := by
    intro v hv
    simp only [sdm, Finset.mem_image] at hv
    obtain ⟨p, hp, rfl⟩ := hv
    by_cases hpm : p ∈ m.offDiag
    · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ hpm)
    · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_sdiff.mpr ⟨hp, hpm⟩))
  have h3 := Finset.card_le_card h2
  have h4 := Finset.card_union_le (sdm m) ((R.offDiag \ m.offDiag).image (fun p => 81 + p.1 - p.2))
  have h5 : ((R.offDiag \ m.offDiag).image (fun p => 81 + p.1 - p.2)).card
      ≤ (R.offDiag \ m.offDiag).card := Finset.card_image_le
  have h6 : (R.offDiag \ m.offDiag).card = R.offDiag.card - m.offDiag.card :=
    Finset.card_sdiff_of_subset (Finset.offDiag_mono h)
  have h7 : m.offDiag.card ≤ R.offDiag.card := Finset.card_le_card (Finset.offDiag_mono h)
  have h8 : R.offDiag.card ≤ 210 := by
    rw [Finset.offDiag_card]
    have := hR.card
    generalize R.card = n at this
    interval_cases n <;> omega
  omega

theorem card_union_sdiff_le (U V : Finset ℕ) : (U ∪ V).card ≤ U.card + (V \ U).card := by
  rw [← Finset.union_sdiff_self_eq_union]
  exact Finset.card_union_le _ _

/-- every mark of a good ruler outside `m` covers many missing differences -/
theorem filter_bound {R m : Finset ℕ} (hR : Good R) (h : m ⊆ R) {q : ℕ} (hq : q ∈ R) (hqm : q ∉ m) :
    (m.card + 1) * m.card ≤ 48 + (sdm m).card + 2 * (m.filter (fun a => 81 + q - a ∉ sdm m)).card := by
  have hm : ∀ x ∈ m, x ≤ 81 := fun x hx => hR.le x (h hx)
  have hq81 : q ≤ 81 := hR.le q hq
  have hsub : insert q m ⊆ R := Finset.insert_subset hq h
  have hb := budget hR hsub
  have hcard : (insert q m).offDiag.card = (m.card + 1) * m.card := by
    rw [Finset.offDiag_card, Finset.card_insert_of_notMem hqm]
    exact Nat.sub_eq_of_eq_add (by ring)
  rw [hcard, sdm_insert hm hqm hq81] at hb
  set c := (m.filter (fun a => 81 + q - a ∉ sdm m)).card with hc
  have hA : ((m.image (· + (81 - q))) \ sdm m).card ≤ c := by
    have : (m.image (· + (81 - q))) \ sdm m ⊆ (m.filter (fun a => 81 + q - a ∉ sdm m)).image (· + (81 - q)) := by
      intro v hv
      obtain ⟨hv1, hv2⟩ := Finset.mem_sdiff.mp hv
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hv1
      refine Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr ⟨ha, fun hin => hv2 ?_⟩, rfl⟩
      have := sdm_symm hm hin
      have ha81 := hm a ha
      have e : 162 - (81 + q - a) = a + (81 - q) := by omega
      rwa [e] at this
    exact (Finset.card_le_card this).trans Finset.card_image_le
  have hB : (((m.image (81 - ·)).image (· + q)) \ (sdm m ∪ m.image (· + (81 - q)))).card ≤ c := by
    have : ((m.image (81 - ·)).image (· + q)) \ (sdm m ∪ m.image (· + (81 - q)))
        ⊆ (m.filter (fun a => 81 + q - a ∉ sdm m)).image (fun a => 81 - a + q) := by
      intro v hv
      obtain ⟨hv1, hv2⟩ := Finset.mem_sdiff.mp hv
      obtain ⟨b, hb', rfl⟩ := Finset.mem_image.mp hv1
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hb'
      refine Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr ⟨ha, fun hin => hv2 ?_⟩, rfl⟩
      have ha81 := hm a ha
      have e : 81 - a + q = 81 + q - a := by omega
      rw [e]
      exact Finset.mem_union_left _ hin
    exact (Finset.card_le_card this).trans Finset.card_image_le
  have h1 := card_union_sdiff_le (sdm m ∪ m.image (· + (81 - q))) ((m.image (81 - ·)).image (· + q))
  have h2 := card_union_sdiff_le (sdm m) (m.image (· + (81 - q)))
  omega


/-! ### The search -/

def cN : Nat := 15
def cE2 : Nat := 48
def cP : Nat := 256 ^ 81
def cBIG : Nat := 256 ^ 164
def cALL : Nat := (256 ^ 82 - 1) / 255
def cFULL : Nat := (256 ^ 163 - 1) / 255 - 256 ^ 81

abbrev St := Nat → Nat → Nat → Nat → Bool

/-! singles loop -/
noncomputable def lS3 (g : St) (k1 thr M Mr : Nat) (ih : Nat → Nat → Bool) (S F pb q D1 : Nat) : Bool :=
  Bool.rec (motive := fun _ => Bool)
    (Bool.rec (motive := fun _ => Bool)
      (ih (Nat.xor S pb) (Nat.lor F pb))
      (Bool.rec (motive := fun _ => Bool) false
        (ih (Nat.xor S pb) (Nat.lor F pb))
        (g (Nat.lor M pb) (Nat.lor Mr q) F D1))
      (Nat.ble thr (Nat.mod D1 255)))
    (Bool.rec (motive := fun _ => Bool) (ih (Nat.xor S pb) (Nat.lor F pb)) false (Nat.beq D1 cFULL))
    (Nat.beq k1 cN)

noncomputable def lS2 (g : St) (k1 thr M Mr Ds : Nat) (ih : Nat → Nat → Bool) (S F pb q : Nat) : Bool :=
  lS3 g k1 thr M Mr ih S F pb q (Nat.lor (Nat.lor Ds (Nat.mul M q)) (Nat.mul Mr pb))

noncomputable def lS1 (g : St) (k1 thr M Mr Ds : Nat) (ih : Nat → Nat → Bool) (S F pb : Nat) : Bool :=
  lS2 g k1 thr M Mr Ds ih S F pb (Nat.div cP pb)

noncomputable def lS0 (g : St) (k1 thr M Mr Ds : Nat) (ih : Nat → Nat → Bool) (S F : Nat) : Bool :=
  Bool.rec (motive := fun _ => Bool) (lS1 g k1 thr M Mr Ds ih S F (Nat.gcd S cBIG)) true (Nat.beq S 0)

noncomputable def loopS (g : St) (k1 thr M Mr Ds : Nat) (n : Nat) : Nat → Nat → Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → Bool) (fun _ _ => false) (fun _ ih => lS0 g k1 thr M Mr Ds ih) n

/-! doubles loop -/
noncomputable def lD4 (g : St) (k2 thr F : Nat) (ih : Nat → Bool) (X pb M2 Mr2 D2 : Nat) : Bool :=
  Bool.rec (motive := fun _ => Bool)
    (Bool.rec (motive := fun _ => Bool)
      (ih (Nat.xor X pb))
      (Bool.rec (motive := fun _ => Bool) false (ih (Nat.xor X pb)) (g M2 Mr2 F D2))
      (Nat.ble thr (Nat.mod D2 255)))
    (Bool.rec (motive := fun _ => Bool) (ih (Nat.xor X pb)) false (Nat.beq D2 cFULL))
    (Nat.beq k2 cN)

noncomputable def lD3 (g : St) (k2 thr F : Nat) (ih : Nat → Bool) (X pb M1 Mr1 D1 pb2 q2 : Nat) : Bool :=
  lD4 g k2 thr F ih X pb (Nat.lor M1 pb2) (Nat.lor Mr1 q2) (Nat.lor (Nat.lor D1 (Nat.mul M1 q2)) (Nat.mul Mr1 pb2))

noncomputable def lD2 (g : St) (k2 thr dp M Mr F Ds : Nat) (ih : Nat → Bool) (X pb q : Nat) : Bool :=
  lD3 g k2 thr F ih X pb (Nat.lor M pb) (Nat.lor Mr q) (Nat.lor (Nat.lor Ds (Nat.mul M q)) (Nat.mul Mr pb))
    (Nat.mul pb dp) (Nat.div q dp)

noncomputable def lD1 (g : St) (k2 thr dp M Mr F Ds : Nat) (ih : Nat → Bool) (X pb : Nat) : Bool :=
  lD2 g k2 thr dp M Mr F Ds ih X pb (Nat.div cP pb)

noncomputable def lD0 (g : St) (k2 thr dp M Mr F Ds : Nat) (ih : Nat → Bool) (X : Nat) : Bool :=
  Bool.rec (motive := fun _ => Bool) (lD1 g k2 thr dp M Mr F Ds ih X (Nat.gcd X cBIG)) true (Nat.beq X 0)

noncomputable def loopD (g : St) (k2 thr dp M Mr F Ds : Nat) (n : Nat) : Nat → Bool :=
  Nat.rec (motive := fun _ => Nat → Bool) (fun _ => false) (fun _ ih => lD0 g k2 thr dp M Mr F Ds ih) n

/-! node -/
noncomputable def nD (f : Nat → St) (k M Mr F Ds dp S Gf : Nat) : Bool :=
  loopD (f (Nat.succ (Nat.succ k))) (Nat.succ (Nat.succ k))
    (Nat.sub (Nat.mul (Nat.succ (Nat.succ k)) (Nat.succ k)) cE2) dp M Mr (Nat.lor F S) Ds 100
    (Nat.land Gf (Nat.div Gf dp))

noncomputable def nC (f : Nat → St) (k M Mr F Ds G dp S : Nat) : Bool :=
  Bool.rec (motive := fun _ => Bool) false
    (Bool.rec (motive := fun _ => Bool) true (nD f k M Mr F Ds dp S (Nat.xor G S))
      (Nat.ble (Nat.succ (Nat.succ k)) cN))
    (loopS (f (Nat.succ k)) (Nat.succ k) (Nat.sub (Nat.mul (Nat.succ k) k) cE2) M Mr Ds 100 S F)

noncomputable def nB (f : Nat → St) (k M Mr F Ds G dp : Nat) : Bool :=
  nC f k M Mr F Ds G dp (Nat.land (Nat.lor (Nat.mul M dp) (Nat.div M dp)) G)

noncomputable def nA (f : Nat → St) (k M Mr F Ds W : Nat) : Bool :=
  Bool.rec (motive := fun _ => Bool)
    (nB f k M Mr F Ds
      (Nat.land
        (Nat.shiftRight
          (Nat.add (Nat.mul (Nat.div (Nat.mul W M) cP) 2)
            (Nat.mul (Nat.sub 128 (Nat.sub (Nat.sub (Nat.mul k (Nat.succ k)) cE2) (Nat.mod Ds 255))) cALL)) 7)
        (Nat.xor cALL (Nat.lor M F)))
      (Nat.div cP (Nat.gcd W cBIG)))
    false (Nat.beq W 0)

noncomputable def nBody (h : Nat → St) (k0 : Nat) (f : Nat → St) (k M Mr F Ds : Nat) : Bool :=
  Bool.rec (motive := fun _ => Bool) (nA f k M Mr F Ds (Nat.xor cFULL Ds)) (h k M Mr F Ds) (Nat.ble k0 k)

noncomputable def node (h : Nat → St) (k0 : Nat) (fuel : Nat) : Nat → St :=
  Nat.rec (motive := fun _ => Nat → St) (fun _ _ _ _ _ => false) (fun _ ih => nBody h k0 ih) fuel



/-! ### Soundness of the search -/

theorem cALL_enc : cALL = enc (Finset.range 82) := by
  unfold cALL enc
  rw [Nat.geomSum_eq (by norm_num)]

theorem cFULL_enc : cFULL = enc fullS := by
  have h : enc (Finset.range 163) = 256 ^ 81 + enc fullS := by
    rw [fullS, ← enc_insert (Finset.notMem_erase _ _), Finset.insert_erase (by simp)]
  have h2 : enc (Finset.range 163) = (256 ^ 163 - 1) / 255 := by
    unfold enc; rw [Nat.geomSum_eq (by norm_num)]
  unfold cFULL
  omega

theorem cBIG_eq : cBIG = 2 ^ 1312 := by
  unfold cBIG; rw [show (256 : ℕ) = 2 ^ 8 by norm_num, ← pow_mul]

theorem brec_true {a b c : Bool} (h : Bool.rec (motive := fun _ => Bool) a b c = true) :
    (c = false ∧ a = true) ∨ (c = true ∧ b = true) := by
  cases c
  · exact Or.inl ⟨rfl, h⟩
  · exact Or.inr ⟨rfl, h⟩

theorem enc_single (p : ℕ) : enc {p} = 256 ^ p := by simp [enc]

theorem enc_erase {s : Finset ℕ} {p : ℕ} (hp : p ∈ s) : Nat.xor (enc s) (256 ^ p) = enc (s.erase p) := by
  rw [← enc_single, enc_xor s {p} (Finset.singleton_subset_iff.mpr hp), Finset.sdiff_singleton_eq_erase]

theorem enc_add1 (s : Finset ℕ) (p : ℕ) : Nat.lor (enc s) (256 ^ p) = enc (s ∪ {p}) := by
  rw [← enc_single, enc_lor]

theorem insert_eq_union (p : ℕ) (m : Finset ℕ) : insert p m = m ∪ {p} :=
  (Finset.insert_eq p m).trans (Finset.union_comm _ _)

theorem enc_gcd_big {s : Finset ℕ} (hs : s.Nonempty) (h : ∀ x ∈ s, x ≤ 162) :
    Nat.gcd (enc s) cBIG = 256 ^ (s.min' hs) := by
  rw [cBIG_eq]; exact enc_gcd hs (fun x hx => by have := h x hx; omega)

theorem cP_div {p : ℕ} (hp : p ≤ 81) : Nat.div cP (256 ^ p) = 256 ^ (81 - p) := by
  show 256 ^ 81 / 256 ^ p = _
  exact Nat.pow_div hp (by norm_num)

/-- encodings of the state after adding the mark `p` -/
theorem child_enc {m : Finset ℕ} (hm : ∀ x ∈ m, x ≤ 81) {p : ℕ} (hp : p ∉ m) (hp81 : p ≤ 81) :
    Nat.lor (enc m) (256 ^ p) = enc (insert p m) ∧
    Nat.lor (enc (m.image (81 - ·))) (256 ^ (81 - p)) = enc ((insert p m).image (81 - ·)) ∧
    Nat.lor (Nat.lor (enc (sdm m)) (Nat.mul (enc m) (256 ^ (81 - p))))
        (Nat.mul (enc (m.image (81 - ·))) (256 ^ p)) = enc (sdm (insert p m)) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [enc_add1, insert_eq_union]
  · rw [enc_add1, Finset.image_insert, insert_eq_union]
  · rw [enc_mul, enc_mul, enc_lor, enc_lor, sdm_insert hm hp hp81]

theorem sdm_card_lt {m : Finset ℕ} (hm : ∀ x ∈ m, x ≤ 81) : (sdm m).card < 255 := by
  have := Finset.card_le_card (sdm_sub_full hm)
  rw [fullS_card] at this; omega

def NoR (m fs : Finset ℕ) : Prop := ∀ R, Good R → m ⊆ R → (∀ x ∈ fs, x ∉ R) → False

theorem loopS_sound (g : St) (m : Finset ℕ) (hm : ∀ x ∈ m, x ≤ 81)
    (hg : ∀ p fs, p ∉ m → p ≤ 81 → (∀ x ∈ fs, x ≤ 81) →
        Nat.beq (Nat.succ m.card) cN = false →
        g (enc (insert p m)) (enc ((insert p m).image (81 - ·))) (enc fs) (enc (sdm (insert p m))) = true →
        NoR (insert p m) fs) :
    ∀ (n : ℕ) (s fs : Finset ℕ), s.card ≤ n → (∀ x ∈ s, x ≤ 81 ∧ x ∉ m) → (∀ x ∈ fs, x ≤ 81) →
      loopS g (Nat.succ m.card) (Nat.sub (Nat.mul (Nat.succ m.card) m.card) cE2)
        (enc m) (enc (m.image (81 - ·))) (enc (sdm m)) n (enc s) (enc fs) = true →
      ∀ R, Good R → m ⊆ R → (∀ x ∈ fs, x ∉ R) → ∀ p ∈ s, p ∉ R := by
  intro n
  induction n with
  | zero =>
    intro s fs hc _ _ _ R _ _ _ p hp
    have : s = ∅ := Finset.card_eq_zero.mp (by omega)
    rw [this] at hp; simp at hp
  | succ n ih =>
    intro s fs hc hs hfs hrun R hR hmR hav
    by_cases hse : s = ∅
    · intro p hp; rw [hse] at hp; simp at hp
    have hne : s.Nonempty := Finset.nonempty_iff_ne_empty.mpr hse
    have hrun' : lS0 g (Nat.succ m.card) (Nat.sub (Nat.mul (Nat.succ m.card) m.card) cE2)
        (enc m) (enc (m.image (81 - ·))) (enc (sdm m))
        (loopS g (Nat.succ m.card) (Nat.sub (Nat.mul (Nat.succ m.card) m.card) cE2)
          (enc m) (enc (m.image (81 - ·))) (enc (sdm m)) n) (enc s) (enc fs) = true := hrun
    unfold lS0 at hrun'
    rcases brec_true hrun' with ⟨_, h1⟩ | ⟨h0, _⟩
    swap
    · exact absurd (enc_eq_zero.mp (Nat.eq_of_beq_eq_true h0)) hse
    -- the chosen mark
    have hpmem : s.min' hne ∈ s := Finset.min'_mem s hne
    have hgcd : Nat.gcd (enc s) cBIG = 256 ^ (s.min' hne) :=
      enc_gcd_big hne (fun x hx => by have := (hs x hx).1; omega)
    generalize s.min' hne = p at hpmem hgcd
    obtain ⟨hp81, hpm⟩ := hs p hpmem
    obtain ⟨eM, eMr, eD⟩ := child_enc hm hpm hp81
    unfold lS1 lS2 lS3 at h1
    rw [hgcd, cP_div hp81, eM, eMr, eD, enc_erase hpmem, enc_add1] at h1
    -- the rest of the loop succeeded
    have hcont : loopS g (Nat.succ m.card) (Nat.sub (Nat.mul (Nat.succ m.card) m.card) cE2)
        (enc m) (enc (m.image (81 - ·))) (enc (sdm m)) n (enc (s.erase p)) (enc (fs ∪ {p})) = true ∧
        (p ∈ R → False) := by
      have hcard : (insert p m).offDiag.card = (m.card + 1) * m.card := by
        rw [Finset.offDiag_card, Finset.card_insert_of_notMem hpm]
        exact Nat.sub_eq_of_eq_add (by ring)
      have hm' : ∀ x ∈ insert p m, x ≤ 81 := by
        intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx
        · exact hp81
        · exact hm x hx
      rcases brec_true h1 with ⟨hk, h2⟩ | ⟨hk, h2⟩
      · -- fewer than 15 marks after adding p
        rcases brec_true h2 with ⟨hb, h3⟩ | ⟨hb, h3⟩
        · refine ⟨h3, fun hpR => ?_⟩
          have hsub : insert p m ⊆ R := Finset.insert_subset hpR hmR
          have hbud := budget hR hsub
          rw [hcard] at hbud
          have hle : Nat.sub (Nat.mul (Nat.succ m.card) m.card) cE2 ≤ Nat.mod (enc (sdm (insert p m))) 255 := by
            rw [enc_mod, Nat.mod_eq_of_lt (sdm_card_lt hm')]
            show (m.card + 1) * m.card - 48 ≤ _
            omega
          rw [Nat.ble_eq_true_of_le hle] at hb
          exact Bool.noConfusion hb
        · rcases brec_true h3 with ⟨_, h4⟩ | ⟨hgt, h4⟩
          · exact Bool.noConfusion h4
          · refine ⟨h4, fun hpR => ?_⟩
            exact hg p fs hpm hp81 hfs hk hgt R hR (Finset.insert_subset hpR hmR) hav
      · -- exactly 15 marks after adding p
        rcases brec_true h2 with ⟨hb, h3⟩ | ⟨_, h3⟩
        · refine ⟨h3, fun hpR => ?_⟩
          have hsub : insert p m ⊆ R := Finset.insert_subset hpR hmR
          have hk15 : Nat.succ m.card = 15 := Nat.eq_of_beq_eq_true hk
          have hRe : insert p m = R := Finset.eq_of_subset_of_card_le hsub (by
            rw [Finset.card_insert_of_notMem hpm]; have := hR.card; omega)
          have hfull : sdm (insert p m) = fullS :=
            Finset.Subset.antisymm (sdm_sub_full hm') (by rw [hRe]; exact hR.full)
          rw [hfull, ← cFULL_enc] at hb
          have : Nat.beq cFULL cFULL = true := Nat.beq_refl _
          rw [this] at hb
          exact Bool.noConfusion hb
        · exact Bool.noConfusion h3
    obtain ⟨hc1, hpR⟩ := hcont
    have hih := ih (s.erase p) (fs ∪ {p}) (by rw [Finset.card_erase_of_mem hpmem]; omega)
      (fun x hx => hs x (Finset.mem_of_mem_erase hx))
      (fun x hx => by
        rcases Finset.mem_union.mp hx with hx | hx
        · exact hfs x hx
        · rw [Finset.mem_singleton.mp hx]; exact hp81)
      hc1 R hR hmR
      (fun x hx => by
        rcases Finset.mem_union.mp hx with hx | hx
        · exact hav x hx
        · rw [Finset.mem_singleton.mp hx]; exact hpR)
    intro p' hp'
    by_cases hpp : p' = p
    · rw [hpp]; exact hpR
    · exact hih p' (Finset.mem_erase.mpr ⟨hpp, hp'⟩)



theorem pmul (a b : ℕ) : Nat.mul (256 ^ a) (256 ^ b) = 256 ^ (a + b) := (pow_add 256 a b).symm

theorem pdiv {a b : ℕ} (h : b ≤ a) : Nat.div (256 ^ a) (256 ^ b) = 256 ^ (a - b) :=
  Nat.pow_div h (by norm_num)

theorem loopD_sound (g : St) (m : Finset ℕ) (hm : ∀ x ∈ m, x ≤ 81) (d : ℕ) (hd : 1 ≤ d)
    (fs : Finset ℕ)
    (hg : ∀ x, x ∉ m → x + d ∉ m → x + d ≤ 81 →
        Nat.beq (Nat.succ (Nat.succ m.card)) cN = false →
        g (enc (insert (x + d) (insert x m))) (enc ((insert (x + d) (insert x m)).image (81 - ·)))
          (enc fs) (enc (sdm (insert (x + d) (insert x m)))) = true →
        NoR (insert (x + d) (insert x m)) fs) :
    ∀ (n : ℕ) (s : Finset ℕ), s.card ≤ n → (∀ x ∈ s, x + d ≤ 81 ∧ x ∉ m ∧ x + d ∉ m) →
      loopD g (Nat.succ (Nat.succ m.card))
        (Nat.sub (Nat.mul (Nat.succ (Nat.succ m.card)) (Nat.succ m.card)) cE2) (256 ^ d)
        (enc m) (enc (m.image (81 - ·))) (enc fs) (enc (sdm m)) n (enc s) = true →
      ∀ R, Good R → m ⊆ R → (∀ x ∈ fs, x ∉ R) → ∀ x ∈ s, ¬ (x ∈ R ∧ x + d ∈ R) := by
  intro n
  induction n with
  | zero =>
    intro s hc _ _ R _ _ _ x hx
    have : s = ∅ := Finset.card_eq_zero.mp (by omega)
    rw [this] at hx; simp at hx
  | succ n ih =>
    intro s hc hs hrun R hR hmR hav
    by_cases hse : s = ∅
    · intro x hx; rw [hse] at hx; simp at hx
    have hne : s.Nonempty := Finset.nonempty_iff_ne_empty.mpr hse
    have hrun' : lD0 g (Nat.succ (Nat.succ m.card))
        (Nat.sub (Nat.mul (Nat.succ (Nat.succ m.card)) (Nat.succ m.card)) cE2) (256 ^ d)
        (enc m) (enc (m.image (81 - ·))) (enc fs) (enc (sdm m))
        (loopD g (Nat.succ (Nat.succ m.card))
          (Nat.sub (Nat.mul (Nat.succ (Nat.succ m.card)) (Nat.succ m.card)) cE2) (256 ^ d)
          (enc m) (enc (m.image (81 - ·))) (enc fs) (enc (sdm m)) n) (enc s) = true := hrun
    unfold lD0 at hrun'
    rcases brec_true hrun' with ⟨_, h1⟩ | ⟨h0, _⟩
    swap
    · exact absurd (enc_eq_zero.mp (Nat.eq_of_beq_eq_true h0)) hse
    have hxmem : s.min' hne ∈ s := Finset.min'_mem s hne
    have hgcd : Nat.gcd (enc s) cBIG = 256 ^ (s.min' hne) :=
      enc_gcd_big hne (fun x hx => by have := (hs x hx).1; omega)
    generalize s.min' hne = x at hxmem hgcd
    obtain ⟨hxd81, hxm, hxdm⟩ := hs x hxmem
    have hx81 : x ≤ 81 := by omega
    obtain ⟨eM1, eMr1, eD1⟩ := child_enc hm hxm hx81
    have hm1 : ∀ y ∈ insert x m, y ≤ 81 := by
      intro y hy; rcases Finset.mem_insert.mp hy with rfl | hy
      · exact hx81
      · exact hm y hy
    have hxdm1 : x + d ∉ insert x m := by
      intro h; rcases Finset.mem_insert.mp h with h | h
      · omega
      · exact hxdm h
    obtain ⟨eM2, eMr2, eD2⟩ := child_enc hm1 hxdm1 hxd81
    unfold lD1 lD2 lD3 lD4 at h1
    rw [hgcd, cP_div hx81, eM1, eMr1, eD1, pmul, pdiv (show d ≤ 81 - x by omega), Nat.sub_sub,
      eM2, eMr2, eD2, enc_erase hxmem] at h1
    have hcont : loopD g (Nat.succ (Nat.succ m.card))
          (Nat.sub (Nat.mul (Nat.succ (Nat.succ m.card)) (Nat.succ m.card)) cE2) (256 ^ d)
          (enc m) (enc (m.image (81 - ·))) (enc fs) (enc (sdm m)) n (enc (s.erase x)) = true ∧
        ((x ∈ R ∧ x + d ∈ R) → False) := by
      have hc2 : (insert (x + d) (insert x m)).card = m.card + 2 := by
        rw [Finset.card_insert_of_notMem hxdm1, Finset.card_insert_of_notMem hxm]
      have hcard : (insert (x + d) (insert x m)).offDiag.card = (m.card + 2) * (m.card + 1) := by
        rw [Finset.offDiag_card, hc2]
        exact Nat.sub_eq_of_eq_add (by ring)
      have hm2 : ∀ y ∈ insert (x + d) (insert x m), y ≤ 81 := by
        intro y hy; rcases Finset.mem_insert.mp hy with rfl | hy
        · exact hxd81
        · exact hm1 y hy
      have hsubR : (x ∈ R ∧ x + d ∈ R) → insert (x + d) (insert x m) ⊆ R := fun h =>
        Finset.insert_subset h.2 (Finset.insert_subset h.1 hmR)
      rcases brec_true h1 with ⟨hk, h2⟩ | ⟨hk, h2⟩
      · rcases brec_true h2 with ⟨hb, h3⟩ | ⟨hb, h3⟩
        · refine ⟨h3, fun hxR => ?_⟩
          have hbud := budget hR (hsubR hxR)
          rw [hcard] at hbud
          have hle : Nat.sub (Nat.mul (Nat.succ (Nat.succ m.card)) (Nat.succ m.card)) cE2 ≤
              Nat.mod (enc (sdm (insert (x + d) (insert x m)))) 255 := by
            rw [enc_mod, Nat.mod_eq_of_lt (sdm_card_lt hm2)]
            show (m.card + 2) * (m.card + 1) - 48 ≤ _
            omega
          rw [Nat.ble_eq_true_of_le hle] at hb
          exact Bool.noConfusion hb
        · rcases brec_true h3 with ⟨_, h4⟩ | ⟨hgt, h4⟩
          · exact Bool.noConfusion h4
          · exact ⟨h4, fun hxR => hg x hxm hxdm hxd81 hk hgt R hR (hsubR hxR) hav⟩
      · rcases brec_true h2 with ⟨hb, h3⟩ | ⟨_, h3⟩
        · refine ⟨h3, fun hxR => ?_⟩
          have hk15 : Nat.succ (Nat.succ m.card) = 15 := Nat.eq_of_beq_eq_true hk
          have hRe : insert (x + d) (insert x m) = R :=
            Finset.eq_of_subset_of_card_le (hsubR hxR) (by
              rw [hc2]; have := hR.card; omega)
          have hfull : sdm (insert (x + d) (insert x m)) = fullS :=
            Finset.Subset.antisymm (sdm_sub_full hm2) (by rw [hRe]; exact hR.full)
          rw [hfull, ← cFULL_enc] at hb
          have : Nat.beq cFULL cFULL = true := Nat.beq_refl _
          rw [this] at hb
          exact Bool.noConfusion hb
        · exact Bool.noConfusion h3
    obtain ⟨hc1, hxR⟩ := hcont
    have hih := ih (s.erase x) (by rw [Finset.card_erase_of_mem hxmem]; omega)
      (fun y hy => hs y (Finset.mem_of_mem_erase hy)) hc1 R hR hmR hav
    intro x' hx'
    by_cases hxx : x' = x
    · rw [hxx]; exact hxR
    · exact hih x' (Finset.mem_erase.mpr ⟨hxx, hx'⟩)

/-- the candidate filter of a node keeps every further mark of a good ruler -/
theorem filter_sound {m fs : Finset ℕ} (hm : ∀ x ∈ m, x ≤ 81) (hfs : ∀ x ∈ fs, x ≤ 81)
    (hk : m.card ≤ 14) :
    ∃ g : Finset ℕ,
      Nat.land
        (Nat.shiftRight
          (Nat.add (Nat.mul (Nat.div (Nat.mul (enc (fullS \ sdm m)) (enc m)) cP) 2)
            (Nat.mul (Nat.sub 128 (Nat.sub (Nat.sub (Nat.mul m.card (Nat.succ m.card)) cE2)
              (Nat.mod (enc (sdm m)) 255))) cALL)) 7)
        (Nat.xor cALL (Nat.lor (enc m) (enc fs))) = enc g ∧
      (∀ p ∈ g, p ≤ 81 ∧ p ∉ m ∧ p ∉ fs) ∧
      (∀ R, Good R → m ⊆ R → (∀ x ∈ fs, x ∉ R) → ∀ q ∈ R, q ∉ m → q ∈ g) := by
  have hz : ∀ i, dg (Nat.div (Nat.mul (enc (fullS \ sdm m)) (enc m)) cP) i =
      (m.filter (fun a => a ≤ i + 81 ∧ i + 81 - a ∈ fullS \ sdm m)).card := by
    intro i
    show dg (enc (fullS \ sdm m) * enc m / 256 ^ 81) i = _
    rw [dg_div, mul_comm, dg_conv m _ (by omega) (i + 81)]
  have hcdef : Nat.sub 128 (Nat.sub (Nat.sub (Nat.mul m.card (Nat.succ m.card)) cE2)
      (Nat.mod (enc (sdm m)) 255)) = 128 - (m.card * (m.card + 1) - 48 - (sdm m).card) := by
    rw [enc_mod, Nat.mod_eq_of_lt (sdm_card_lt hm)]; rfl
  rw [hcdef]
  generalize Nat.div (Nat.mul (enc (fullS \ sdm m)) (enc m)) cP = z at hz ⊢
  generalize hcd : 128 - (m.card * (m.card + 1) - 48 - (sdm m).card) = c
  have hzle : ∀ i, dg z i ≤ 14 := fun i => by
    rw [hz]; exact (Finset.card_filter_le _ _).trans hk
  have hzz : ∀ i, dg (z + z) i = dg z i + dg z i := fun i =>
    dg_add _ _ (fun j => by have := hzle j; omega) i
  have hce : ∀ i, dg (c * enc (Finset.range 82)) i = if i ∈ Finset.range 82 then c else 0 :=
    fun i => dg_mul_enc c (by omega) _ i
  have hX : ∀ i, dg (z + z + c * enc (Finset.range 82)) i =
      dg z i + dg z i + (if i ∈ Finset.range 82 then c else 0) := by
    intro i
    rw [dg_add _ _ (fun j => by rw [hzz, hce]; have := hzle j; split_ifs <;> omega) i, hzz, hce]
  have hXeq : Nat.add (Nat.mul z 2) (Nat.mul c cALL) = z + z + c * enc (Finset.range 82) := by
    rw [cALL_enc]; show z * 2 + c * enc _ = _; ring
  have hsub : m ∪ fs ⊆ Finset.range 82 := by
    intro x hx; rw [Finset.mem_range]
    rcases Finset.mem_union.mp hx with h | h
    · have := hm x h; omega
    · have := hfs x h; omega
  refine ⟨(Finset.range 82 \ (m ∪ fs)).filter
    (fun p => 128 ≤ dg (z + z + c * enc (Finset.range 82)) p), ?_, ?_, ?_⟩
  · rw [hXeq, enc_lor, cALL_enc, enc_xor _ _ hsub, enc_thr]
  · intro p hp
    have h1 := (Finset.mem_filter.mp hp).1
    rw [Finset.mem_sdiff, Finset.mem_range, Finset.mem_union] at h1
    exact ⟨by omega, fun h => h1.2 (Or.inl h), fun h => h1.2 (Or.inr h)⟩
  · intro R hR hmR hav q hqR hqm
    have hq81 := hR.le q hqR
    refine Finset.mem_filter.mpr ⟨?_, ?_⟩
    · rw [Finset.mem_sdiff, Finset.mem_range, Finset.mem_union]
      exact ⟨by omega, fun h => h.elim hqm (fun h => hav q h hqR)⟩
    · rw [hX, if_pos (Finset.mem_range.mpr (by omega)), hz]
      have hfb := filter_bound hR hmR hqR hqm
      rw [Nat.mul_comm (m.card + 1) m.card] at hfb
      have hfe : m.filter (fun a => a ≤ q + 81 ∧ q + 81 - a ∈ fullS \ sdm m) =
          m.filter (fun a => 81 + q - a ∉ sdm m) := by
        apply Finset.filter_congr
        intro a ha
        have ha81 := hm a ha
        have hne : a ≠ q := fun h => hqm (h ▸ ha)
        rw [Finset.mem_sdiff, mem_fullS, Nat.add_comm q 81]
        constructor
        · exact fun h => h.2.2
        · exact fun h => ⟨by omega, ⟨by omega, by omega⟩, h⟩
      rw [hfe]
      omega

theorem node_sound (h : Nat → St) (k0 : ℕ)
    (hh : ∀ m fs : Finset ℕ, (∀ x ∈ m, x ≤ 81) → (∀ x ∈ fs, x ≤ 81) → m.card ≤ 14 →
        h m.card (enc m) (enc (m.image (81 - ·))) (enc fs) (enc (sdm m)) = true → NoR m fs) :
    ∀ (fuel : ℕ) (m fs : Finset ℕ), (∀ x ∈ m, x ≤ 81) → (∀ x ∈ fs, x ≤ 81) → m.card ≤ 14 →
        node h k0 fuel m.card (enc m) (enc (m.image (81 - ·))) (enc fs) (enc (sdm m)) = true →
        NoR m fs := by
  intro fuel
  induction fuel with
  | zero => intro m fs _ _ _ hrun; exact Bool.noConfusion hrun
  | succ fuel ih =>
    intro m fs hm hfs hk hrun R hR hmR hav
    have hrun' : nBody h k0 (node h k0 fuel) m.card (enc m) (enc (m.image (81 - ·))) (enc fs)
        (enc (sdm m)) = true := hrun
    unfold nBody at hrun'
    rcases brec_true hrun' with ⟨_, h1⟩ | ⟨_, h1⟩
    swap
    · exact hh m fs hm hfs hk h1 R hR hmR hav
    have hW : Nat.xor cFULL (enc (sdm m)) = enc (fullS \ sdm m) := by
      rw [cFULL_enc, enc_xor _ _ (sdm_sub_full hm)]
    rw [hW] at h1
    unfold nA at h1
    rcases brec_true h1 with ⟨hw0, h2⟩ | ⟨_, h2⟩
    swap
    · exact Bool.noConfusion h2
    have hwne : (fullS \ sdm m).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro he
      rw [he, enc_empty] at hw0
      exact Bool.noConfusion hw0
    have hgcd := enc_gcd_big hwne (fun x hx => (mem_fullS.mp (Finset.mem_sdiff.mp hx).1).1)
    have hv0 := Finset.min'_mem _ hwne
    have hvmin : ∀ y ∈ fullS \ sdm m, (fullS \ sdm m).min' hwne ≤ y :=
      fun y hy => Finset.min'_le _ y hy
    generalize (fullS \ sdm m).min' hwne = v0 at hgcd hv0 hvmin
    obtain ⟨hv0f, hv0s⟩ := Finset.mem_sdiff.mp hv0
    obtain ⟨hv0le, hv0ne⟩ := mem_fullS.mp hv0f
    have hv80 : v0 ≤ 80 := by
      have hsym : 162 - v0 ∈ fullS \ sdm m := by
        refine Finset.mem_sdiff.mpr ⟨mem_fullS.mpr ⟨by omega, by omega⟩, fun hc => hv0s ?_⟩
        have := sdm_symm hm hc
        rwa [show 162 - (162 - v0) = v0 by omega] at this
      have := hvmin _ hsym
      omega
    obtain ⟨g, hG, hgp, hgR⟩ := filter_sound hm hfs hk
    rw [hgcd, cP_div (show v0 ≤ 81 by omega), hG] at h2
    obtain ⟨d, hd⟩ : ∃ d, d = 81 - v0 := ⟨_, rfl⟩
    rw [← hd] at h2
    have hd1 : 1 ≤ d := by omega
    unfold nB nC at h2
    have hS : Nat.land (Nat.lor (Nat.mul (enc m) (256 ^ d)) (Nat.div (enc m) (256 ^ d))) (enc g) =
        enc ((m.image (· + d) ∪ (m.filter (d ≤ ·)).image (· - d)) ∩ g) := by
      rw [enc_mul, enc_div, enc_lor, enc_land]
    rw [hS] at h2
    generalize hsdef : (m.image (· + d) ∪ (m.filter (d ≤ ·)).image (· - d)) ∩ g = s at h2
    have hsg : s ⊆ g := by rw [← hsdef]; exact Finset.inter_subset_right
    have hg82 : g ⊆ Finset.range 82 := fun x hx => Finset.mem_range.mpr (by
      have := (hgp x hx).1; omega)
    rcases brec_true h2 with ⟨_, h3⟩ | ⟨hls, h3⟩
    · exact Bool.noConfusion h3
    have hm' : ∀ p, p ≤ 81 → ∀ x ∈ insert p m, x ≤ 81 := by
      intro p hp x hx; rcases Finset.mem_insert.mp hx with rfl | hx
      · exact hp
      · exact hm x hx
    have hsR := loopS_sound (node h k0 fuel (Nat.succ m.card)) m hm
      (fun p fs' hpm hp81 hfs' hkb hrunc => by
        have hcard : (insert p m).card = Nat.succ m.card := Finset.card_insert_of_notMem hpm
        rw [← hcard] at hrunc
        have hne15 : Nat.succ m.card ≠ 15 := Nat.ne_of_beq_eq_false hkb
        exact ih (insert p m) fs' (hm' p hp81) hfs' (by rw [hcard]; omega) hrunc)
      100 s fs ((Finset.card_le_card (hsg.trans hg82)).trans (by simp))
      (fun x hx => ⟨(hgp x (hsg hx)).1, (hgp x (hsg hx)).2.1⟩) hfs hls R hR hmR hav
    -- the missing distance is measured in `R`
    obtain ⟨a, haR, b, hbR, hab, hv⟩ := mem_sdm.mp (hR.full hv0f)
    have ha81 := hR.le a haR
    have hb81 := hR.le b hbR
    have hba : b = a + d := by omega
    by_cases ham : a ∈ m
    · have hbm : b ∉ m := fun hb => hv0s (mem_sdm.mpr ⟨a, ham, b, hb, hab, hv⟩)
      have hbg := hgR R hR hmR hav b hbR hbm
      have hbs : b ∈ s := by
        rw [← hsdef]
        exact Finset.mem_inter.mpr ⟨Finset.mem_union_left _
          (Finset.mem_image.mpr ⟨a, ham, hba.symm⟩), hbg⟩
      exact hsR b hbs hbR
    by_cases hbm : b ∈ m
    · have hag := hgR R hR hmR hav a haR ham
      have has : a ∈ s := by
        rw [← hsdef]
        exact Finset.mem_inter.mpr ⟨Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨b, Finset.mem_filter.mpr ⟨hbm, by omega⟩, by omega⟩), hag⟩
      exact hsR a has haR
    have hag := hgR R hR hmR hav a haR ham
    have hbg := hgR R hR hmR hav b hbR hbm
    have hbm1 : b ∉ insert a m := by
      intro hc; rcases Finset.mem_insert.mp hc with hc | hc
      · exact hab hc.symm
      · exact hbm hc
    rcases brec_true h3 with ⟨hble, _⟩ | ⟨hble, h4⟩
    · have hsub : insert b (insert a m) ⊆ R :=
        Finset.insert_subset hbR (Finset.insert_subset haR hmR)
      have hc := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem hbm1, Finset.card_insert_of_notMem ham] at hc
      have hRc := hR.card
      have hle : Nat.succ (Nat.succ m.card) ≤ cN := by show m.card + 2 ≤ 15; omega
      rw [Nat.ble_eq_true_of_le hle] at hble
      exact Bool.noConfusion hble
    have hk2 : Nat.succ (Nat.succ m.card) ≤ 15 := Nat.le_of_ble_eq_true hble
    unfold nD at h4
    have hGf : Nat.xor (enc g) (enc s) = enc (g \ s) := enc_xor _ _ hsg
    have hFS : Nat.lor (enc fs) (enc s) = enc (fs ∪ s) := enc_lor _ _
    have hX : Nat.land (enc (g \ s)) (Nat.div (enc (g \ s)) (256 ^ d)) =
        enc ((g \ s) ∩ ((g \ s).filter (d ≤ ·)).image (· - d)) := by
      rw [enc_div, enc_land]
    rw [hGf, hFS, hX] at h4
    have hfs2 : ∀ x ∈ fs ∪ s, x ≤ 81 := by
      intro x hx; rcases Finset.mem_union.mp hx with hx | hx
      · exact hfs x hx
      · exact (hgp x (hsg hx)).1
    have hav2 : ∀ x ∈ fs ∪ s, x ∉ R := by
      intro x hx; rcases Finset.mem_union.mp hx with hx | hx
      · exact hav x hx
      · exact hsR x hx
    have hdR := loopD_sound (node h k0 fuel (Nat.succ (Nat.succ m.card))) m hm d hd1 (fs ∪ s)
      (fun x hxm hxdm hxd81 hkb hrunc => by
        have hxdm1 : x + d ∉ insert x m := by
          intro hc; rcases Finset.mem_insert.mp hc with hc | hc
          · omega
          · exact hxdm hc
        have hcard : (insert (x + d) (insert x m)).card = Nat.succ (Nat.succ m.card) := by
          rw [Finset.card_insert_of_notMem hxdm1, Finset.card_insert_of_notMem hxm]
        rw [← hcard] at hrunc
        have hne15 : Nat.succ (Nat.succ m.card) ≠ 15 := Nat.ne_of_beq_eq_false hkb
        exact ih (insert (x + d) (insert x m)) (fs ∪ s)
          (hm' (x + d) hxd81 |> fun _ => by
            intro y hy; rcases Finset.mem_insert.mp hy with rfl | hy
            · exact hxd81
            · exact hm' x (by omega) y hy)
          hfs2 (by rw [hcard]; omega) hrunc)
      100 ((g \ s) ∩ ((g \ s).filter (d ≤ ·)).image (· - d))
      ((Finset.card_le_card ((Finset.inter_subset_left.trans Finset.sdiff_subset).trans hg82)).trans
        (by simp))
      (fun x hx => by
        obtain ⟨hx1, hx2⟩ := Finset.mem_inter.mp hx
        obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp hx2
        obtain ⟨hy1, hy2⟩ := Finset.mem_filter.mp hy
        have hyg := hgp y (Finset.mem_sdiff.mp hy1).1
        have hxy : x + d = y := by omega
        exact ⟨by omega, (hgp x (Finset.mem_sdiff.mp hx1).1).2.1, by rw [hxy]; exact hyg.2.1⟩)
      h4 R hR hmR hav2 a
      (Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr ⟨hag, fun hc => hsR a hc haR⟩,
        Finset.mem_image.mpr ⟨b, Finset.mem_filter.mpr
          ⟨Finset.mem_sdiff.mpr ⟨hbg, fun hc => hsR b hc hbR⟩, by omega⟩, by omega⟩⟩)
    exact hdR ⟨haR, by rw [← hba]; exact hbR⟩



/-! ### Combining the slices -/

def hfalse : Nat → St := fun _ _ _ _ _ => false

def M0 : Nat := 1 + 256 + 256 ^ 81
def Mr0 : Nat := 256 ^ 81 + 256 ^ 80 + 1
def Ds0 : Nat := 256 ^ 80 + 256 ^ 82 + 1 + 256 ^ 162 + 256 + 256 ^ 161

noncomputable def hslice (J j : Nat) : Nat → St := fun k M Mr F Ds =>
  Bool.rec (motive := fun _ => Bool) true (node hfalse 100 30 k M Mr F Ds)
    (Nat.beq (Nat.mod (Nat.mod M 1000003) J) j)

noncomputable def slice (J j : Nat) : Bool := node (hslice J j) 9 30 3 M0 Mr0 0 Ds0

noncomputable def hfull : Nat → St := fun k M Mr F Ds => node hfalse 100 30 k M Mr F Ds

def Imp (J : ℕ) (b : ℕ → Bool) (b' : Bool) : Prop := (∀ j < J, b j = true) → b' = true

theorem imp_rec {J : ℕ} (c : Bool) {a b : ℕ → Bool} {a' b' : Bool} (ha : Imp J a a')
    (hb : Imp J b b') :
    Imp J (fun j => Bool.rec (motive := fun _ => Bool) (a j) (b j) c)
      (Bool.rec (motive := fun _ => Bool) a' b' c) := by
  cases c
  · exact ha
  · exact hb

theorem imp_rec_dep {J : ℕ} {c b : ℕ → Bool} {c' b' : Bool} (hc : Imp J c c') (hb : Imp J b b') :
    Imp J (fun j => Bool.rec (motive := fun _ => Bool) false (b j) (c j))
      (Bool.rec (motive := fun _ => Bool) false b' c') := by
  intro H
  have h1 : c' = true := hc (fun j hj => by
    have h : Bool.rec (motive := fun _ => Bool) false (b j) (c j) = true := H j hj
    rcases brec_true h with ⟨_, h⟩ | ⟨h, _⟩
    · exact Bool.noConfusion h
    · exact h)
  have h2 : b' = true := hb (fun j hj => by
    have h : Bool.rec (motive := fun _ => Bool) false (b j) (c j) = true := H j hj
    rcases brec_true h with ⟨_, h⟩ | ⟨_, h⟩
    · exact Bool.noConfusion h
    · exact h)
  rw [h1, h2]

theorem imp_const {J : ℕ} (hJ : 0 < J) (b : Bool) : Imp J (fun _ => b) b := fun H => H 0 hJ

theorem loopS_imp {J : ℕ} (hJ : 0 < J) (gs : ℕ → St) (g : St)
    (hg : ∀ a b c d, Imp J (fun j => gs j a b c d) (g a b c d)) (k1 thr M Mr Ds : ℕ) :
    ∀ n S F, Imp J (fun j => loopS (gs j) k1 thr M Mr Ds n S F) (loopS g k1 thr M Mr Ds n S F) := by
  intro n
  induction n with
  | zero => intro S F; exact imp_const hJ false
  | succ n ih =>
    intro S F
    show Imp J (fun j => lS0 (gs j) k1 thr M Mr Ds (loopS (gs j) k1 thr M Mr Ds n) S F)
      (lS0 g k1 thr M Mr Ds (loopS g k1 thr M Mr Ds n) S F)
    unfold lS0 lS1 lS2 lS3
    exact imp_rec _ (imp_rec _ (imp_rec _ (ih _ _) (imp_rec_dep (hg _ _ _ _) (ih _ _)))
      (imp_rec _ (ih _ _) (imp_const hJ _))) (imp_const hJ _)

theorem loopD_imp {J : ℕ} (hJ : 0 < J) (gs : ℕ → St) (g : St)
    (hg : ∀ a b c d, Imp J (fun j => gs j a b c d) (g a b c d)) (k2 thr dp M Mr F Ds : ℕ) :
    ∀ n X, Imp J (fun j => loopD (gs j) k2 thr dp M Mr F Ds n X) (loopD g k2 thr dp M Mr F Ds n X) := by
  intro n
  induction n with
  | zero => intro X; exact imp_const hJ false
  | succ n ih =>
    intro X
    show Imp J (fun j => lD0 (gs j) k2 thr dp M Mr F Ds (loopD (gs j) k2 thr dp M Mr F Ds n) X)
      (lD0 g k2 thr dp M Mr F Ds (loopD g k2 thr dp M Mr F Ds n) X)
    unfold lD0 lD1 lD2 lD3 lD4
    exact imp_rec _ (imp_rec _ (imp_rec _ (ih _) (imp_rec_dep (hg _ _ _ _) (ih _)))
      (imp_rec _ (ih _) (imp_const hJ _))) (imp_const hJ _)

theorem node_imp {J : ℕ} (hJ : 0 < J) (hs : ℕ → ℕ → St) (h : ℕ → St) (k0 : ℕ)
    (hh : ∀ k a b c d, Imp J (fun j => hs j k a b c d) (h k a b c d)) :
    ∀ fuel k M Mr F Ds,
      Imp J (fun j => node (hs j) k0 fuel k M Mr F Ds) (node h k0 fuel k M Mr F Ds) := by
  intro fuel
  induction fuel with
  | zero => intro k M Mr F Ds; exact imp_const hJ false
  | succ fuel ih =>
    intro k M Mr F Ds
    show Imp J (fun j => nBody (hs j) k0 (node (hs j) k0 fuel) k M Mr F Ds)
      (nBody h k0 (node h k0 fuel) k M Mr F Ds)
    unfold nBody nA nB nC nD
    exact imp_rec _
      (imp_rec _
        (imp_rec_dep
          (loopS_imp hJ (fun j => node (hs j) k0 fuel (Nat.succ k)) (node h k0 fuel (Nat.succ k))
            (ih _) _ _ _ _ _ _ _ _)
          (imp_rec _ (imp_const hJ _)
            (loopD_imp hJ (fun j => node (hs j) k0 fuel (Nat.succ (Nat.succ k)))
              (node h k0 fuel (Nat.succ (Nat.succ k))) (ih _) _ _ _ _ _ _ _ _ _)))
        (imp_const hJ _))
      (hh _ _ _ _ _)

theorem slices_full (H : ∀ j < 48, slice 48 j = true) : node hfull 9 30 3 M0 Mr0 0 Ds0 = true := by
  refine node_imp (J := 48) (by norm_num) (fun j => hslice 48 j) hfull 9 ?_ 30 3 M0 Mr0 0 Ds0 H
  intro k M Mr F Ds H'
  have h : hslice 48 (Nat.mod (Nat.mod M 1000003) 48) k M Mr F Ds = true :=
    H' (Nat.mod (Nat.mod M 1000003) 48) (Nat.mod_lt _ (by norm_num))
  unfold hslice at h
  rw [Nat.beq_refl] at h
  exact h

theorem sdm0 : sdm {0, 1, 81} = {80, 82, 0, 162, 1, 161} := by decide

theorem no_good (H : ∀ j < 48, slice 48 j = true) : NoR {0, 1, 81} ∅ := by
  have h1 := slices_full H
  have hm0 : ∀ x ∈ ({0, 1, 81} : Finset ℕ), x ≤ 81 := by decide
  have e1 : M0 = enc {0, 1, 81} := by
    rw [show ({0, 1, 81} : Finset ℕ) = insert 0 (insert 1 {81}) from rfl,
      enc_insert (by decide), enc_insert (by decide), enc_single]
    unfold M0; norm_num
  have e2 : Mr0 = enc (({0, 1, 81} : Finset ℕ).image (81 - ·)) := by
    rw [show (({0, 1, 81} : Finset ℕ).image (81 - ·)) = insert 81 (insert 80 {0}) by decide,
      enc_insert (by decide), enc_insert (by decide), enc_single]
    unfold Mr0; norm_num
  have e3 : Ds0 = enc (sdm {0, 1, 81}) := by
    rw [sdm0, show ({80, 82, 0, 162, 1, 161} : Finset ℕ) =
        insert 80 (insert 82 (insert 0 (insert 162 (insert 1 {161})))) from rfl,
      enc_insert (by decide), enc_insert (by decide), enc_insert (by decide),
      enc_insert (by decide), enc_insert (by decide), enc_single]
    unfold Ds0; norm_num
  have h2 : node hfull 9 30 ({0, 1, 81} : Finset ℕ).card (enc {0, 1, 81})
      (enc (({0, 1, 81} : Finset ℕ).image (81 - ·))) (enc ∅) (enc (sdm {0, 1, 81})) = true := by
    rw [← e1, ← e2, ← e3, enc_empty]; exact h1
  exact node_sound hfull 9
    (fun m fs hm hfs hk hrun =>
      node_sound hfalse 100 (fun _ _ _ _ _ hr => Bool.noConfusion hr) 30 m fs hm hfs hk hrun)
    30 {0, 1, 81} ∅ hm0 (by simp) (by decide) h2



/-! ### Second search: the two ends of a ruler with segments at most 8 -/

abbrev St2 := Nat → Nat → Nat → Nat → Nat → Nat → Nat → Bool

def band (a b : Bool) : Bool := Bool.rec (motive := fun _ => Bool) false b a
def bimp (a b : Bool) : Bool := Bool.rec (motive := fun _ => Bool) true b a

noncomputable def qBody (f : St2) (p P A B la lb D : Nat) : Bool :=
  Bool.rec (motive := fun _ => Bool)
    (band (bimp (band (Nat.ble (Nat.succ p) (Nat.add la 8)) (band (Nat.ble (Nat.succ p) (Nat.add lb 8))
              (Nat.ble 1 (Nat.mod (Nat.div (Nat.mul A B) P) 256))))
            (f (Nat.succ p) (Nat.mul P 256) A B la lb D))
      (band (bimp (band (Nat.ble (Nat.succ p) (Nat.add lb 8))
                (Nat.ble (Nat.add D (Nat.sub (Nat.add la 8) p)) 38))
              (f (Nat.succ p) (Nat.mul P 256) (Nat.add P A) B p lb (Nat.add D (Nat.sub (Nat.add la 8) p))))
        (band (bimp (band (Nat.ble (Nat.succ p) (Nat.add la 8))
                  (Nat.ble (Nat.add D (Nat.sub (Nat.add lb 8) p)) 38))
                (f (Nat.succ p) (Nat.mul P 256) A (Nat.add P B) la p (Nat.add D (Nat.sub (Nat.add lb 8) p))))
          (bimp (Nat.ble (Nat.add (Nat.add D (Nat.sub (Nat.add la 8) p)) (Nat.sub (Nat.add lb 8) p)) 38)
            (f (Nat.succ p) (Nat.mul P 256) (Nat.add P A) (Nat.add P B) p p
              (Nat.add (Nat.add D (Nat.sub (Nat.add la 8) p)) (Nat.sub (Nat.add lb 8) p)))))))
    false (Nat.ble 31 p)

noncomputable def qrec (fuel : Nat) : St2 :=
  Nat.rec (motive := fun _ => St2) (fun _ _ _ _ _ _ _ => false) (fun _ ih => qBody ih) fuel


theorem band_true {a b : Bool} (h : band a b = true) : a = true ∧ b = true := by
  cases a
  · exact Bool.noConfusion h
  · exact ⟨rfl, h⟩

theorem bimp_true {a b : Bool} (h : bimp a b = true) (ha : a = true) : b = true := by
  subst ha; exact h

theorem band_intro {a b : Bool} (ha : a = true) (hb : b = true) : band a b = true := by
  subst ha; exact hb

/-- marks with steps of at most 8 between `u` and `v` -/
theorem gap_count (S : Finset ℕ) (v : ℕ) (hv : v ∈ S)
    (hgap : ∀ x ∈ S, x + 8 < v → ∃ y ∈ S, x < y ∧ y ≤ x + 8) :
    ∀ n u, u ∈ S → u ≤ v → v - u ≤ n →
      v - u ≤ 8 * (S.filter (fun z => u < z ∧ z ≤ v)).card := by
  intro n
  induction n with
  | zero => intro u _ _ h; omega
  | succ n ih =>
    intro u hu huv hn
    by_cases h8 : u + 8 < v
    · obtain ⟨y, hy, huy, hy8⟩ := hgap u hu h8
      have h1 := ih y hy (by omega) (by omega)
      have hsub : insert y (S.filter (fun z => y < z ∧ z ≤ v)) ⊆
          S.filter (fun z => u < z ∧ z ≤ v) := by
        intro z hz
        rcases Finset.mem_insert.mp hz with h | hz
        · rw [h]; exact Finset.mem_filter.mpr ⟨hy, huy, by omega⟩
        · have h2 := Finset.mem_filter.mp hz
          exact Finset.mem_filter.mpr ⟨h2.1, by omega, h2.2.2⟩
      have hc := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem (by simp)] at hc
      omega
    · by_cases huv' : u = v
      · omega
      · have h2 : v ∈ S.filter (fun z => u < z ∧ z ≤ v) :=
          Finset.mem_filter.mpr ⟨hv, by omega, le_refl v⟩
        have h3 := Finset.card_pos.mpr ⟨v, h2⟩
        omega

theorem card_filter_add_le (A : Finset ℕ) (P Q : ℕ → Prop) [DecidablePred P] [DecidablePred Q]
    (h : ∀ x ∈ A, P x → Q x → False) : (A.filter P).card + (A.filter Q).card ≤ A.card := by
  rw [← Finset.card_union_of_disjoint]
  · exact Finset.card_le_card
      (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
  · rw [Finset.disjoint_left]
    intro x hx hy
    exact h x (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2

structure Inv2 (A B : Finset ℕ) (p la lb D : ℕ) : Prop where
  la_mem : la ∈ A
  la_lt : la < p
  la_max : ∀ x ∈ A, x < p → x ≤ la
  lb_mem : lb ∈ B
  lb_lt : lb < p
  lb_max : ∀ x ∈ B, x < p → x ≤ lb
  eq : la + lb + D + 16 = 8 * ((A.filter (· < p)).card + (B.filter (· < p)).card)

theorem side_bound {A : Finset ℕ} (hA : ∀ x ∈ A, x ≤ 30)
    (hgA : ∀ x ∈ A, x + 8 ≤ 30 → ∃ y ∈ A, x < y ∧ y ≤ x + 8) {p la : ℕ}
    (hla : la ∈ A) (hmax : ∀ x ∈ A, x < p → x ≤ la) {a : ℕ} (ha : a ∈ A) :
    a + 8 * (A.filter (· < p)).card ≤ la + 8 * A.card := by
  by_cases hle : a ≤ la
  · have := Finset.card_le_card (Finset.filter_subset (· < p) A)
    omega
  · have h1 := gap_count A a ha (fun x hx hxa => hgA x hx (by have := hA a ha; omega)) (a - la) la
      hla (by omega) le_rfl
    have h2 := card_filter_add_le A (· < p) (fun z => la < z ∧ z ≤ a)
      (fun x hx h3 h4 => by have := hmax x hx h3; omega)
    omega

theorem inv_bound {A B : Finset ℕ} (hA : ∀ x ∈ A, x ≤ 30) (hB : ∀ x ∈ B, x ≤ 30)
    (hgA : ∀ x ∈ A, x + 8 ≤ 30 → ∃ y ∈ A, x < y ∧ y ≤ x + 8)
    (hgB : ∀ x ∈ B, x + 8 ≤ 30 → ∃ y ∈ B, x < y ∧ y ≤ x + 8) {p la lb D : ℕ}
    (I : Inv2 A B p la lb D) {a b : ℕ} (ha : a ∈ A) (hb : b ∈ B) :
    a + b + 16 + D ≤ 8 * (A.card + B.card) := by
  have h1 := side_bound hA hgA I.la_mem I.la_max ha
  have h2 := side_bound hB hgB I.lb_mem I.lb_max hb
  have h3 := I.eq
  omega

theorem filter_succ_in {A : Finset ℕ} {p : ℕ} (h : p ∈ A) :
    A.filter (· < p + 1) = insert p (A.filter (· < p)) := by
  ext x; simp only [Finset.mem_filter, Finset.mem_insert]
  constructor
  · rintro ⟨hx, hlt⟩
    by_cases hxp : x = p
    · exact Or.inl hxp
    · exact Or.inr ⟨hx, by omega⟩
  · rintro (hxp | ⟨hx, hlt⟩)
    · rw [hxp]; exact ⟨h, by omega⟩
    · exact ⟨hx, by omega⟩

theorem filter_succ_out {A : Finset ℕ} {p : ℕ} (h : p ∉ A) :
    A.filter (· < p + 1) = A.filter (· < p) := by
  apply Finset.filter_congr
  intro x hx
  have : x ≠ p := fun e => h (e ▸ hx)
  omega

theorem card_filter_lt_le (A : Finset ℕ) (p : ℕ) : (A.filter (· < p)).card ≤ p := by
  have h : A.filter (· < p) ⊆ Finset.range p :=
    fun x hx => Finset.mem_range.mpr (Finset.mem_filter.mp hx).2
  simpa using Finset.card_le_card h

theorem qrec_sound {A B : Finset ℕ} (hA : ∀ x ∈ A, x ≤ 30) (hB : ∀ x ∈ B, x ≤ 30)
    (hgA : ∀ x ∈ A, x + 8 ≤ 30 → ∃ y ∈ A, x < y ∧ y ≤ x + 8)
    (hgB : ∀ x ∈ B, x + 8 ≤ 30 → ∃ y ∈ B, x < y ∧ y ≤ x + 8)
    (hcov : ∀ t, t ≤ 30 → ∃ a ∈ A, ∃ b ∈ B, a + b = t) :
    ∀ fuel p la lb D, Inv2 A B p la lb D → 1 ≤ p →
      qrec fuel p (256 ^ p) (enc (A.filter (· < p))) (enc (B.filter (· < p))) la lb D = true →
      ∀ a ∈ A, ∀ b ∈ B, a + b + 55 ≤ 8 * (A.card + B.card) := by
  intro fuel
  induction fuel with
  | zero => intro p la lb D _ _ hrun; exact Bool.noConfusion hrun
  | succ fuel ih =>
    intro p la lb D I hp1 hrun a ha b hb
    have hrun' : qBody (qrec fuel) p (256 ^ p) (enc (A.filter (· < p)))
        (enc (B.filter (· < p))) la lb D = true := hrun
    unfold qBody at hrun'
    rcases brec_true hrun' with ⟨hp31, h1⟩ | ⟨_, h1⟩
    swap
    · exact Bool.noConfusion h1
    have hp30 : p ≤ 30 := by
      by_contra hc
      rw [Nat.ble_eq_true_of_le (show 31 ≤ p by omega)] at hp31
      exact Bool.noConfusion hp31
    obtain ⟨c00, h1⟩ := band_true h1
    obtain ⟨c10, h1⟩ := band_true h1
    obtain ⟨c01, c11⟩ := band_true h1
    have hlaA := I.la_mem
    have hlaL := I.la_lt
    have hlbB := I.lb_mem
    have hlbL := I.lb_lt
    have fA1 : p ≤ la + 8 := by
      by_contra hc
      obtain ⟨y, hy, h2, h3⟩ := hgA la hlaA (by omega)
      have := I.la_max y hy (by omega)
      omega
    have fA2 : p ∉ A → p + 1 ≤ la + 8 := by
      intro hpA
      by_contra hc
      obtain ⟨y, hy, h2, h3⟩ := hgA la hlaA (by omega)
      have hyp : y ≠ p := fun e => hpA (e ▸ hy)
      have := I.la_max y hy (by omega)
      omega
    have fB1 : p ≤ lb + 8 := by
      by_contra hc
      obtain ⟨y, hy, h2, h3⟩ := hgB lb hlbB (by omega)
      have := I.lb_max y hy (by omega)
      omega
    have fB2 : p ∉ B → p + 1 ≤ lb + 8 := by
      intro hpB
      by_contra hc
      obtain ⟨y, hy, h2, h3⟩ := hgB lb hlbB (by omega)
      have hyp : y ≠ p := fun e => hpB (e ▸ hy)
      have := I.lb_max y hy (by omega)
      omega
    have hP : Nat.mul (256 ^ p) 256 = 256 ^ (p + 1) := (pow_succ 256 p).symm
    rw [hP] at c00 c10 c01 c11
    have eA : p ∈ A → Nat.add (256 ^ p) (enc (A.filter (· < p))) = enc (A.filter (· < p + 1)) := by
      intro h
      rw [filter_succ_in h, enc_insert (by simp)]; rfl
    have eB : p ∈ B → Nat.add (256 ^ p) (enc (B.filter (· < p))) = enc (B.filter (· < p + 1)) := by
      intro h
      rw [filter_succ_in h, enc_insert (by simp)]; rfl
    have cA : p ∈ A → (A.filter (· < p + 1)).card = (A.filter (· < p)).card + 1 := by
      intro h; rw [filter_succ_in h, Finset.card_insert_of_notMem (by simp)]
    have cB : p ∈ B → (B.filter (· < p + 1)).card = (B.filter (· < p)).card + 1 := by
      intro h; rw [filter_succ_in h, Finset.card_insert_of_notMem (by simp)]
    have hEq := I.eq
    have mA : p ∉ A → ∀ x ∈ A, x < p + 1 → x ≤ la := fun hpA x hx hlt =>
      I.la_max x hx (by have : x ≠ p := fun e => hpA (e ▸ hx); omega)
    have mB : p ∉ B → ∀ x ∈ B, x < p + 1 → x ≤ lb := fun hpB x hx hlt =>
      I.lb_max x hx (by have : x ≠ p := fun e => hpB (e ▸ hx); omega)
    by_cases hpA : p ∈ A <;> by_cases hpB : p ∈ B
    · have I' : Inv2 A B (p + 1) p p (D + (la + 8 - p) + (lb + 8 - p)) :=
        ⟨hpA, by omega, fun x _ hx => by omega, hpB, by omega, fun x _ hx => by omega, by
          rw [cA hpA, cB hpB]; omega⟩
      by_cases hbud : D + (la + 8 - p) + (lb + 8 - p) ≤ 38
      · have hc := bimp_true c11 (Nat.ble_eq_true_of_le hbud)
        rw [eA hpA, eB hpB] at hc
        exact ih (p + 1) p p _ I' (by omega) hc a ha b hb
      · have := inv_bound hA hB hgA hgB I' ha hb
        omega
    · have I' : Inv2 A B (p + 1) p lb (D + (la + 8 - p)) :=
        ⟨hpA, by omega, fun x _ hx => by omega, hlbB, by omega, mB hpB, by
          rw [cA hpA, filter_succ_out hpB]; omega⟩
      by_cases hbud : D + (la + 8 - p) ≤ 38
      · have hc := bimp_true c10
          (band_intro (Nat.ble_eq_true_of_le (fB2 hpB)) (Nat.ble_eq_true_of_le hbud))
        rw [eA hpA] at hc
        have hc' : qrec fuel (p + 1) (256 ^ (p + 1)) (enc (A.filter (· < p + 1)))
            (enc (B.filter (· < p + 1))) p lb (D + (la + 8 - p)) = true := by
          rw [filter_succ_out hpB]; exact hc
        exact ih (p + 1) p lb _ I' (by omega) hc' a ha b hb
      · have := inv_bound hA hB hgA hgB I' ha hb
        omega
    · have I' : Inv2 A B (p + 1) la p (D + (lb + 8 - p)) :=
        ⟨hlaA, by omega, mA hpA, hpB, by omega, fun x _ hx => by omega, by
          rw [cB hpB, filter_succ_out hpA]; omega⟩
      by_cases hbud : D + (lb + 8 - p) ≤ 38
      · have hc := bimp_true c01
          (band_intro (Nat.ble_eq_true_of_le (fA2 hpA)) (Nat.ble_eq_true_of_le hbud))
        rw [eB hpB] at hc
        have hc' : qrec fuel (p + 1) (256 ^ (p + 1)) (enc (A.filter (· < p + 1)))
            (enc (B.filter (· < p + 1))) la p (D + (lb + 8 - p)) = true := by
          rw [filter_succ_out hpA]; exact hc
        exact ih (p + 1) la p _ I' (by omega) hc' a ha b hb
      · have := inv_bound hA hB hgA hgB I' ha hb
        omega
    · have I' : Inv2 A B (p + 1) la lb D :=
        ⟨hlaA, by omega, mA hpA, hlbB, by omega, mB hpB, by
          rw [filter_succ_out hpA, filter_succ_out hpB]; exact hEq⟩
      have hcovp : Nat.ble 1 (Nat.mod (Nat.div (Nat.mul (enc (A.filter (· < p)))
          (enc (B.filter (· < p)))) (256 ^ p)) 256) = true := by
        apply Nat.ble_eq_true_of_le
        show 1 ≤ dg (enc (A.filter (· < p)) * enc (B.filter (· < p))) p
        rw [dg_conv _ _ (by have := card_filter_lt_le A p; omega) p]
        obtain ⟨a0, ha0, b0, hb0, hab⟩ := hcov p hp30
        have ha0p : a0 ≠ p := fun e => hpA (e ▸ ha0)
        have hb0p : b0 ≠ p := fun e => hpB (e ▸ hb0)
        apply Finset.card_pos.mpr
        exact ⟨a0, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨ha0, by omega⟩, by omega,
          Finset.mem_filter.mpr ⟨by rw [show p - a0 = b0 by omega]; exact hb0, by omega⟩⟩⟩
      have hc := bimp_true c00 (band_intro (Nat.ble_eq_true_of_le (fA2 hpA))
        (band_intro (Nat.ble_eq_true_of_le (fB2 hpB)) hcovp))
      have hc' : qrec fuel (p + 1) (256 ^ (p + 1)) (enc (A.filter (· < p + 1)))
          (enc (B.filter (· < p + 1))) la lb D = true := by
        rw [filter_succ_out hpA, filter_succ_out hpB]; exact hc
      exact ih (p + 1) la lb D I' (by omega) hc' a ha b hb

theorem defic30 (Hq : qrec 40 1 256 1 1 0 0 0 = true) {A B : Finset ℕ} (h0A : 0 ∈ A) (h0B : 0 ∈ B)
    (hA : ∀ x ∈ A, x ≤ 30) (hB : ∀ x ∈ B, x ≤ 30)
    (hgA : ∀ x ∈ A, x + 8 ≤ 30 → ∃ y ∈ A, x < y ∧ y ≤ x + 8)
    (hgB : ∀ x ∈ B, x + 8 ≤ 30 → ∃ y ∈ B, x < y ∧ y ≤ x + 8)
    (hcov : ∀ t, t ≤ 30 → ∃ a ∈ A, ∃ b ∈ B, a + b = t) :
    ∀ a ∈ A, ∀ b ∈ B, a + b + 55 ≤ 8 * (A.card + B.card) := by
  have f1 : ∀ S : Finset ℕ, 0 ∈ S → S.filter (· < 1) = {0} := by
    intro S h; ext x; simp only [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨_, h1⟩; omega
    · intro hx; rw [hx]; exact ⟨h, by norm_num⟩
  have I : Inv2 A B 1 0 0 0 :=
    ⟨h0A, by norm_num, fun x _ h => by omega, h0B, by norm_num, fun x _ h => by omega, by
      rw [f1 A h0A, f1 B h0B]; rfl⟩
  have hrun : qrec 40 1 (256 ^ 1) (enc (A.filter (· < 1))) (enc (B.filter (· < 1))) 0 0 0 = true := by
    rw [f1 A h0A, f1 B h0B, enc_single]; exact Hq
  exact qrec_sound hA hB hgA hgB hcov 40 1 0 0 0 I le_rfl hrun



/-! ### Rulers -/

open OMA.S_oeis_a104310

theorem good_of_complete {R : Finset ℕ} (hR : IsCompleteRuler R 81) (hc : R.card ≤ 15) : Good R := by
  obtain ⟨⟨h0, h81, hle⟩, hd⟩ := hR
  refine ⟨hle, hc, ?_⟩
  intro v hv
  obtain ⟨hv1, hv2⟩ := mem_fullS.mp hv
  by_cases h : v < 81
  · obtain ⟨x, hx, y, hy, hxy⟩ := hd (81 - v) (by omega) (by omega)
    have := hle y hy
    exact mem_sdm.mpr ⟨x, hx, y, hy, by omega, by omega⟩
  · obtain ⟨x, hx, y, hy, hxy⟩ := hd (v - 81) (by omega) (by omega)
    have := hle y hy
    exact mem_sdm.mpr ⟨y, hy, x, hx, by omega, by omega⟩

theorem good_reflect {R : Finset ℕ} (hR : Good R) : Good (R.image (81 - ·)) := by
  refine ⟨?_, Finset.card_image_le.trans hR.card, ?_⟩
  · intro x hx
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hx
    exact Nat.sub_le 81 a
  · intro v hv
    obtain ⟨hv1, hv2⟩ := mem_fullS.mp hv
    have hv' : 162 - v ∈ fullS := mem_fullS.mpr ⟨by omega, by omega⟩
    obtain ⟨a, ha, b, hb, hab, he⟩ := mem_sdm.mp (hR.full hv')
    have ha81 := hR.le a ha
    have hb81 := hR.le b hb
    exact mem_sdm.mpr ⟨81 - a, Finset.mem_image.mpr ⟨a, ha, rfl⟩, 81 - b,
      Finset.mem_image.mpr ⟨b, hb, rfl⟩, by omega, by omega⟩

/-- a complete ruler of length 81 has at least 16 marks -/
theorem no15 (H : ∀ j < 48, slice 48 j = true) {R : Finset ℕ} (hR : IsCompleteRuler R 81) :
    16 ≤ R.card := by
  by_contra hc
  have hG := good_of_complete hR (by omega)
  obtain ⟨⟨h0, h81, hle⟩, hd⟩ := hR
  obtain ⟨x, hx, y, hy, hxy⟩ := hd 80 (by norm_num) (by norm_num)
  have hy81 := hle y hy
  have hx01 : x = 0 ∨ x = 1 := by omega
  rcases hx01 with hx0 | hx1
  · have hy80 : y = 80 := by omega
    rw [hy80] at hy
    refine no_good H (R.image (81 - ·)) (good_reflect hG) ?_ (by simp)
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with hz | hz | hz
    · rw [hz]; exact Finset.mem_image.mpr ⟨81, h81, rfl⟩
    · rw [hz]; exact Finset.mem_image.mpr ⟨80, hy, rfl⟩
    · rw [hz]; exact Finset.mem_image.mpr ⟨0, h0, rfl⟩
  · rw [hx1] at hx
    refine no_good H R hG ?_ (by simp)
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with hz | hz | hz
    · rw [hz]; exact h0
    · rw [hz]; exact hx
    · rw [hz]; exact h81

/-- a complete ruler with segments at most 8 wastes at least 39 against the bound `8 * segments` -/
theorem deficit (Hq : qrec 40 1 256 1 1 0 0 0 = true) {R : Finset ℕ} {L : ℕ}
    (hR : IsCompleteRuler R L) (hS : SegmentsAtMost 8 R L) (hL : 60 ≤ L) : L + 47 ≤ 8 * R.card := by
  obtain ⟨⟨h0, hLm, hle⟩, hd⟩ := hR
  have hback : ∀ y ∈ R, 0 < y → ∃ x ∈ R, x < y ∧ y ≤ x + 8 := by
    intro y hy hy0
    have hne : (R.filter (· < y)).Nonempty := ⟨0, Finset.mem_filter.mpr ⟨h0, hy0⟩⟩
    have hx := Finset.max'_mem _ hne
    have hmax : ∀ z ∈ R.filter (· < y), z ≤ (R.filter (· < y)).max' hne :=
      fun z hz => Finset.le_max' _ z hz
    generalize (R.filter (· < y)).max' hne = x at hx hmax
    obtain ⟨hxR, hxy⟩ := Finset.mem_filter.mp hx
    refine ⟨x, hxR, hxy, ?_⟩
    by_contra hc
    obtain ⟨z, hz, hxz, hz8⟩ := hS x hxR (by have := hle y hy; omega)
    have := hmax z (Finset.mem_filter.mpr ⟨hz, by omega⟩)
    omega
  obtain ⟨A, hAdef⟩ : ∃ A : Finset ℕ, A = R.filter (· ≤ 30) := ⟨_, rfl⟩
  obtain ⟨Sf, hSdef⟩ : ∃ Sf : Finset ℕ, Sf = R.filter (fun y => L ≤ y + 30) := ⟨_, rfl⟩
  obtain ⟨B, hBdef⟩ : ∃ B : Finset ℕ, B = Sf.image (L - ·) := ⟨_, rfl⟩
  have hAm : ∀ x, x ∈ A ↔ x ∈ R ∧ x ≤ 30 := fun x => by rw [hAdef, Finset.mem_filter]
  have hSm : ∀ y, y ∈ Sf ↔ y ∈ R ∧ L ≤ y + 30 := fun y => by rw [hSdef, Finset.mem_filter]
  have hBm : ∀ x, x ∈ B ↔ ∃ y ∈ Sf, L - y = x := fun x => by rw [hBdef, Finset.mem_image]
  have h0A : 0 ∈ A := (hAm 0).mpr ⟨h0, by norm_num⟩
  have h0B : 0 ∈ B := (hBm 0).mpr ⟨L, (hSm L).mpr ⟨hLm, by omega⟩, by omega⟩
  have hA : ∀ x ∈ A, x ≤ 30 := fun x hx => ((hAm x).mp hx).2
  have hB : ∀ x ∈ B, x ≤ 30 := by
    intro x hx
    obtain ⟨y, hy, hyx⟩ := (hBm x).mp hx
    have := ((hSm y).mp hy).2
    omega
  have hgA : ∀ x ∈ A, x + 8 ≤ 30 → ∃ y ∈ A, x < y ∧ y ≤ x + 8 := by
    intro x hx hx8
    obtain ⟨hxR, _⟩ := (hAm x).mp hx
    obtain ⟨y, hy, h1, h2⟩ := hS x hxR (by omega)
    exact ⟨y, (hAm y).mpr ⟨hy, by omega⟩, h1, h2⟩
  have hgB : ∀ x ∈ B, x + 8 ≤ 30 → ∃ y ∈ B, x < y ∧ y ≤ x + 8 := by
    intro x hx hx8
    obtain ⟨y0, hy0, hyx⟩ := (hBm x).mp hx
    obtain ⟨hy0R, hy0L⟩ := (hSm y0).mp hy0
    have hy0le := hle y0 hy0R
    obtain ⟨x1, hx1, h1, h2⟩ := hback y0 hy0R (by omega)
    exact ⟨L - x1, (hBm _).mpr ⟨x1, (hSm x1).mpr ⟨hx1, by omega⟩, rfl⟩, by omega, by omega⟩
  have hcov : ∀ t, t ≤ 30 → ∃ a ∈ A, ∃ b ∈ B, a + b = t := by
    intro t ht
    obtain ⟨x, hx, y, hy, hxy⟩ := hd (L - t) (by omega) (by omega)
    have hyL := hle y hy
    exact ⟨x, (hAm x).mpr ⟨hx, by omega⟩, L - y,
      (hBm _).mpr ⟨y, (hSm y).mpr ⟨hy, by omega⟩, rfl⟩, by omega⟩
  have key := defic30 Hq h0A h0B hA hB hgA hgB hcov
  have hAne : A.Nonempty := ⟨0, h0A⟩
  have hSne : Sf.Nonempty := ⟨L, (hSm L).mpr ⟨hLm, by omega⟩⟩
  have haA := Finset.max'_mem A hAne
  have haM : ∀ x ∈ A, x ≤ A.max' hAne := fun x hx => Finset.le_max' A x hx
  generalize A.max' hAne = a at haA haM
  have hyS := Finset.min'_mem Sf hSne
  have hyM : ∀ y ∈ Sf, Sf.min' hSne ≤ y := fun y hy => Finset.min'_le Sf y hy
  generalize Sf.min' hSne = yb at hyS hyM
  obtain ⟨haR, ha30⟩ := (hAm a).mp haA
  obtain ⟨hybR, hybL⟩ := (hSm yb).mp hyS
  have hybL' := hle yb hybR
  have k1 := key a haA (L - yb) ((hBm _).mpr ⟨yb, hyS, rfl⟩)
  have hBc : B.card ≤ Sf.card := by rw [hBdef]; exact Finset.card_image_le
  have hmid := gap_count R yb hybR (fun x hx hxy => hS x hx (by omega)) (yb - a) a haR
    (by omega) le_rfl
  have hcount : A.card + (R.filter (fun z => a < z ∧ z ≤ yb)).card + (Sf.card - 1) ≤ R.card := by
    have hd1 : Disjoint A (R.filter (fun z => a < z ∧ z ≤ yb)) := by
      rw [Finset.disjoint_left]; intro x hx hx2
      have h3 := haM x hx
      have h4 := (Finset.mem_filter.mp hx2).2.1
      omega
    have hd2 : Disjoint (A ∪ R.filter (fun z => a < z ∧ z ≤ yb)) (Sf.erase yb) := by
      rw [Finset.disjoint_left]; intro x hx hx2
      obtain ⟨hne, hxS⟩ := Finset.mem_erase.mp hx2
      have h3 := hyM x hxS
      rcases Finset.mem_union.mp hx with h | h
      · have h4 := haM x h; omega
      · have h4 := (Finset.mem_filter.mp h).2.2; omega
    have hsub : A ∪ R.filter (fun z => a < z ∧ z ≤ yb) ∪ Sf.erase yb ⊆ R := by
      intro x hx
      rcases Finset.mem_union.mp hx with h | h
      · rcases Finset.mem_union.mp h with h | h
        · exact ((hAm x).mp h).1
        · exact (Finset.mem_filter.mp h).1
      · exact ((hSm x).mp (Finset.mem_of_mem_erase h)).1
    have h5 := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1,
      Finset.card_erase_of_mem hyS] at h5
    exact h5
  have hSpos : 0 < Sf.card := Finset.card_pos.mpr hSne
  omega

/-! ### Comparison rulers -/

def encL (l : List ℕ) : ℕ := l.foldr (fun a acc => Nat.lor (256 ^ a) acc) 0

theorem encL_eq (l : List ℕ) : encL l = enc l.toFinset := by
  induction l with
  | nil => simp [encL, enc_empty]
  | cons a t ih =>
    show Nat.lor (256 ^ a) (encL t) = _
    rw [ih, List.toFinset_cons, ← enc_single, enc_lor, Finset.insert_eq]

def covers (M L : ℕ) : Bool :=
  (List.range L).all (fun i => Nat.ble 1 (Nat.land M (Nat.div M (256 ^ (i + 1)))))

def okRuler (c L : ℕ) (l : List ℕ) : Bool :=
  l.contains 0 && (l.contains L && (l.all (fun x => Nat.ble x L) &&
    (Nat.ble (8 * l.length) (L + c) && covers (encL l) L)))

theorem okRuler_sound {c L : ℕ} {l : List ℕ} (h : okRuler c L l = true) :
    IsCompleteRuler l.toFinset L ∧ 8 * l.toFinset.card ≤ L + c := by
  simp only [okRuler, Bool.and_eq_true] at h
  obtain ⟨h0, hL, hall, hcard, hcov⟩ := h
  have h0' : 0 ∈ l := by simpa using h0
  have hL' : L ∈ l := by simpa using hL
  refine ⟨⟨⟨List.mem_toFinset.mpr h0', List.mem_toFinset.mpr hL', ?_⟩, ?_⟩, ?_⟩
  · intro x hx
    exact Nat.le_of_ble_eq_true (List.all_eq_true.mp hall x (List.mem_toFinset.mp hx))
  · intro d hd1 hdL
    have h1 := List.all_eq_true.mp hcov (d - 1) (List.mem_range.mpr (by omega))
    rw [show d - 1 + 1 = d by omega, encL_eq, enc_div, enc_land] at h1
    have h2 : (l.toFinset ∩ (l.toFinset.filter (d ≤ ·)).image (· - d)).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro he
      rw [he, enc_empty] at h1
      exact Bool.noConfusion h1
    obtain ⟨x, hx⟩ := h2
    obtain ⟨hx1, hx2⟩ := Finset.mem_inter.mp hx
    obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp hx2
    obtain ⟨hy1, hy2⟩ := Finset.mem_filter.mp hy
    exact ⟨x, hx1, y, hy1, by omega⟩
  · have h1 := List.toFinset_card_le l
    have h2 := Nat.le_of_ble_eq_true hcard
    omega

theorem big_ruler (L : ℕ) (hL : 180 ≤ L) :
    ∃ C : Finset ℕ, IsCompleteRuler C L ∧ 8 * C.card ≤ L + 46 := by
  refine ⟨Finset.range 16 ∪ (Finset.Icc 1 (L / 16)).image (16 * ·) ∪ {L},
    ⟨⟨?_, ?_, ?_⟩, ?_⟩, ?_⟩
  · simp
  · simp
  · intro x hx
    simp only [Finset.mem_union, Finset.mem_range, Finset.mem_image, Finset.mem_Icc,
      Finset.mem_singleton] at hx
    rcases hx with (hx | ⟨k, ⟨hk1, hk2⟩, hkx⟩) | hx
    · omega
    · omega
    · omega
  · intro d hd1 hdL
    by_cases h : L ≤ d + 15
    · refine ⟨L - d, ?_, L, ?_, by omega⟩
      · simp only [Finset.mem_union, Finset.mem_range]; left; left; omega
      · simp
    · refine ⟨16 * ((d + 15) / 16) - d, ?_, 16 * ((d + 15) / 16), ?_, by omega⟩
      · simp only [Finset.mem_union, Finset.mem_range]; left; left; omega
      · simp only [Finset.mem_union, Finset.mem_image, Finset.mem_Icc]
        left; right
        exact ⟨(d + 15) / 16, ⟨by omega, by omega⟩, rfl⟩
  · have h1 : (Finset.range 16 ∪ (Finset.Icc 1 (L / 16)).image (16 * ·) ∪ {L}).card ≤
        16 + L / 16 + 1 := by
      refine (Finset.card_union_le _ _).trans ?_
      refine Nat.add_le_add ((Finset.card_union_le _ _).trans
        (Nat.add_le_add (by simp) (Finset.card_image_le.trans (by simp)))) (by simp)
    omega


def rulerTab : List (List ℕ) := [
  [0, 1, 6, 11, 16, 20, 24, 28, 35, 42, 49, 78, 79, 80, 81, 82],
  [0, 1, 4, 8, 13, 18, 23, 28, 33, 38, 44, 79, 80, 81, 82, 83],
  [0, 1, 5, 11, 14, 16, 22, 27, 39, 51, 63, 75, 81, 82, 83, 84],
  [0, 1, 2, 7, 12, 17, 22, 31, 45, 49, 58, 77, 81, 83, 84, 85],
  [0, 1, 4, 5, 9, 13, 24, 35, 46, 57, 68, 71, 78, 84, 85, 86],
  [0, 1, 8, 15, 25, 35, 45, 55, 65, 75, 78, 81, 83, 84, 86, 87],
  [0, 1, 2, 8, 15, 16, 26, 36, 46, 56, 66, 76, 79, 83, 85, 88],
  [0, 1, 2, 8, 14, 25, 36, 47, 58, 69, 74, 79, 84, 87, 88, 89],
  [0, 1, 8, 15, 21, 27, 32, 37, 46, 55, 84, 85, 86, 87, 88, 89, 90],
  [0, 1, 8, 15, 21, 27, 32, 37, 46, 55, 85, 86, 87, 88, 89, 90, 91],
  [0, 1, 8, 10, 13, 20, 31, 42, 53, 64, 75, 86, 88, 89, 90, 91, 92],
  [0, 1, 7, 13, 19, 24, 30, 33, 40, 47, 55, 88, 89, 90, 91, 92, 93],
  [0, 1, 5, 10, 14, 26, 38, 50, 62, 74, 77, 84, 85, 91, 92, 93, 94],
  [0, 1, 2, 7, 12, 17, 22, 31, 50, 55, 59, 68, 87, 91, 93, 94, 95],
  [0, 1, 5, 11, 14, 16, 22, 27, 39, 51, 63, 75, 87, 93, 94, 95, 96],
  [0, 1, 4, 5, 9, 13, 24, 35, 46, 57, 68, 79, 82, 89, 95, 96, 97],
  [0, 1, 10, 20, 32, 44, 56, 68, 80, 89, 91, 92, 93, 94, 95, 96, 97, 98],
  [0, 1, 10, 14, 21, 33, 45, 57, 69, 81, 91, 93, 94, 95, 96, 97, 98, 99],
  [0, 1, 9, 18, 29, 40, 51, 62, 73, 84, 92, 94, 95, 96, 97, 98, 99, 100],
  [0, 1, 8, 15, 22, 27, 32, 38, 47, 56, 60, 95, 96, 97, 98, 99, 100, 101],
  [0, 1, 8, 15, 21, 27, 33, 38, 43, 52, 62, 96, 97, 98, 99, 100, 101, 102],
  [0, 1, 7, 10, 15, 21, 27, 33, 40, 49, 56, 64, 98, 99, 100, 101, 102, 103],
  [0, 1, 7, 11, 16, 22, 28, 34, 41, 48, 57, 65, 99, 100, 101, 102, 103, 104],
  [0, 1, 5, 11, 12, 16, 23, 36, 49, 62, 75, 88, 94, 96, 102, 103, 104, 105],
  [0, 1, 11, 22, 35, 48, 60, 73, 86, 96, 98, 99, 100, 101, 102, 103, 104, 105, 106],
  [0, 1, 11, 22, 35, 48, 61, 74, 87, 97, 99, 100, 101, 102, 103, 104, 105, 106, 107],
  [0, 1, 11, 15, 23, 36, 49, 62, 75, 88, 99, 101, 102, 103, 104, 105, 106, 107, 108],
  [0, 1, 9, 17, 25, 34, 45, 55, 67, 77, 90, 102, 103, 104, 105, 106, 107, 108, 109],
  [0, 1, 10, 20, 32, 44, 56, 68, 80, 92, 101, 103, 104, 105, 106, 107, 108, 109, 110],
  [0, 1, 10, 14, 21, 33, 45, 57, 69, 81, 93, 103, 105, 106, 107, 108, 109, 110, 111],
  [0, 1, 8, 15, 21, 26, 32, 38, 48, 57, 66, 67, 106, 107, 108, 109, 110, 111, 112],
  [0, 1, 6, 11, 18, 25, 32, 39, 48, 54, 59, 67, 107, 108, 109, 110, 111, 112, 113],
  [0, 1, 12, 23, 37, 51, 65, 79, 93, 103, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114],
  [0, 1, 12, 24, 38, 52, 65, 79, 93, 104, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115],
  [0, 1, 12, 24, 38, 52, 66, 80, 94, 105, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116],
  [0, 1, 12, 16, 25, 39, 53, 67, 81, 95, 107, 109, 110, 111, 112, 113, 114, 115, 116, 117],
  [0, 1, 11, 21, 34, 47, 60, 73, 86, 99, 108, 110, 111, 112, 113, 114, 115, 116, 117, 118],
  [0, 1, 10, 19, 27, 37, 49, 60, 73, 84, 98, 111, 112, 113, 114, 115, 116, 117, 118, 119],
  [0, 1, 11, 22, 35, 48, 61, 74, 87, 100, 110, 112, 113, 114, 115, 116, 117, 118, 119, 120],
  [0, 1, 11, 15, 23, 36, 49, 62, 75, 88, 101, 112, 114, 115, 116, 117, 118, 119, 120, 121],
  [0, 1, 13, 27, 41, 55, 69, 83, 97, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122],
  [0, 1, 13, 25, 40, 55, 70, 85, 100, 111, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123],
  [0, 1, 13, 26, 41, 56, 70, 85, 100, 112, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124],
  [0, 1, 13, 26, 41, 56, 71, 86, 101, 113, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125],
  [0, 1, 12, 25, 38, 51, 64, 77, 90, 103, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126],
  [0, 1, 12, 24, 38, 51, 64, 78, 91, 105, 116, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127],
  [0, 1, 12, 23, 37, 51, 65, 79, 93, 107, 117, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128],
  [0, 1, 11, 22, 35, 45, 59, 72, 82, 96, 108, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129],
  [0, 1, 14, 29, 43, 59, 73, 89, 103, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130],
  [0, 1, 14, 29, 44, 59, 74, 89, 104, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131],
  [0, 1, 14, 27, 43, 59, 75, 91, 107, 119, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132],
  [0, 1, 14, 28, 44, 60, 75, 91, 107, 120, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133],
  [0, 1, 14, 28, 44, 60, 76, 92, 108, 121, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134],
  [0, 1, 13, 27, 40, 55, 68, 82, 97, 110, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135],
  [0, 1, 13, 27, 41, 55, 69, 83, 97, 111, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136],
  [0, 1, 13, 26, 41, 55, 69, 84, 98, 113, 125, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137],
  [0, 1, 15, 30, 46, 62, 78, 94, 110, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138],
  [0, 1, 15, 31, 46, 63, 78, 95, 110, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139],
  [0, 1, 15, 31, 47, 63, 79, 95, 111, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140],
  [0, 1, 15, 29, 46, 63, 80, 97, 114, 127, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141],
  [0, 1, 15, 30, 47, 64, 80, 97, 114, 128, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142],
  [0, 1, 15, 30, 47, 64, 81, 98, 115, 129, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143],
  [0, 1, 14, 28, 43, 58, 73, 88, 103, 118, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143, 144],
  [0, 1, 14, 29, 43, 59, 73, 88, 104, 118, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143, 144, 145],
  [0, 1, 16, 32, 49, 66, 82, 99, 116, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143, 144, 145, 146],
  [0, 1, 16, 32, 49, 66, 83, 100, 117, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143, 144, 145, 146, 147],
  [0, 1, 16, 33, 49, 67, 83, 101, 117, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143, 144, 145, 146, 147, 148],
  [0, 1, 16, 33, 50, 67, 84, 101, 118, 135, 136, 137, 138, 139, 140, 141, 142, 143, 144, 145, 146, 147, 148, 149],
  [0, 1, 16, 31, 49, 67, 85, 103, 121, 135, 137, 138, 139, 140, 141, 142, 143, 144, 145, 146, 147, 148, 149, 150],
  [0, 1, 16, 32, 50, 68, 85, 103, 121, 136, 138, 139, 140, 141, 142, 143, 144, 145, 146, 147, 148, 149, 150, 151],
  [0, 1, 16, 32, 50, 68, 86, 104, 122, 137, 139, 140, 141, 142, 143, 144, 145, 146, 147, 148, 149, 150, 151, 152],
  [0, 1, 15, 30, 46, 62, 77, 93, 109, 125, 140, 141, 142, 143, 144, 145, 146, 147, 148, 149, 150, 151, 152, 153],
  [0, 1, 17, 34, 51, 69, 87, 105, 122, 139, 140, 141, 142, 143, 144, 145, 146, 147, 148, 149, 150, 151, 152, 153, 154],
  [0, 1, 17, 34, 52, 70, 87, 105, 123, 140, 141, 142, 143, 144, 145, 146, 147, 148, 149, 150, 151, 152, 153, 154, 155],
  [0, 1, 17, 34, 52, 70, 88, 106, 124, 141, 142, 143, 144, 145, 146, 147, 148, 149, 150, 151, 152, 153, 154, 155, 156],
  [0, 1, 17, 35, 52, 71, 88, 107, 124, 142, 143, 144, 145, 146, 147, 148, 149, 150, 151, 152, 153, 154, 155, 156, 157],
  [0, 1, 17, 35, 53, 71, 89, 107, 125, 143, 144, 145, 146, 147, 148, 149, 150, 151, 152, 153, 154, 155, 156, 157, 158],
  [0, 1, 17, 33, 52, 71, 90, 109, 128, 143, 145, 146, 147, 148, 149, 150, 151, 152, 153, 154, 155, 156, 157, 158, 159],
  [0, 1, 17, 34, 53, 72, 90, 109, 128, 144, 146, 147, 148, 149, 150, 151, 152, 153, 154, 155, 156, 157, 158, 159, 160],
  [0, 1, 17, 34, 53, 72, 91, 110, 129, 145, 147, 148, 149, 150, 151, 152, 153, 154, 155, 156, 157, 158, 159, 160, 161],
  [0, 1, 18, 36, 54, 73, 91, 110, 128, 146, 147, 148, 149, 150, 151, 152, 153, 154, 155, 156, 157, 158, 159, 160, 161, 162],
  [0, 1, 18, 36, 54, 73, 92, 111, 129, 147, 148, 149, 150, 151, 152, 153, 154, 155, 156, 157, 158, 159, 160, 161, 162, 163],
  [0, 1, 18, 36, 55, 74, 92, 111, 130, 148, 149, 150, 151, 152, 153, 154, 155, 156, 157, 158, 159, 160, 161, 162, 163, 164],
  [0, 1, 18, 36, 55, 74, 93, 112, 131, 149, 150, 151, 152, 153, 154, 155, 156, 157, 158, 159, 160, 161, 162, 163, 164, 165],
  [0, 1, 18, 37, 55, 75, 93, 113, 131, 150, 151, 152, 153, 154, 155, 156, 157, 158, 159, 160, 161, 162, 163, 164, 165, 166],
  [0, 1, 18, 37, 56, 75, 94, 113, 132, 151, 152, 153, 154, 155, 156, 157, 158, 159, 160, 161, 162, 163, 164, 165, 166, 167],
  [0, 1, 18, 35, 55, 75, 95, 115, 135, 151, 153, 154, 155, 156, 157, 158, 159, 160, 161, 162, 163, 164, 165, 166, 167, 168],
  [0, 1, 18, 36, 56, 76, 95, 115, 135, 152, 154, 155, 156, 157, 158, 159, 160, 161, 162, 163, 164, 165, 166, 167, 168, 169],
  [0, 1, 19, 38, 57, 76, 96, 115, 134, 153, 154, 155, 156, 157, 158, 159, 160, 161, 162, 163, 164, 165, 166, 167, 168, 169, 170],
  [0, 1, 19, 38, 57, 77, 96, 116, 135, 154, 155, 156, 157, 158, 159, 160, 161, 162, 163, 164, 165, 166, 167, 168, 169, 170, 171],
  [0, 1, 19, 38, 57, 77, 97, 117, 136, 155, 156, 157, 158, 159, 160, 161, 162, 163, 164, 165, 166, 167, 168, 169, 170, 171, 172],
  [0, 1, 19, 38, 58, 78, 97, 117, 137, 156, 157, 158, 159, 160, 161, 162, 163, 164, 165, 166, 167, 168, 169, 170, 171, 172, 173],
  [0, 1, 19, 38, 58, 78, 98, 118, 138, 157, 158, 159, 160, 161, 162, 163, 164, 165, 166, 167, 168, 169, 170, 171, 172, 173, 174],
  [0, 1, 19, 39, 58, 79, 98, 119, 138, 158, 159, 160, 161, 162, 163, 164, 165, 166, 167, 168, 169, 170, 171, 172, 173, 174, 175],
  [0, 1, 19, 39, 59, 79, 99, 119, 139, 159, 160, 161, 162, 163, 164, 165, 166, 167, 168, 169, 170, 171, 172, 173, 174, 175, 176],
  [0, 1, 19, 37, 58, 79, 100, 121, 142, 159, 161, 162, 163, 164, 165, 166, 167, 168, 169, 170, 171, 172, 173, 174, 175, 176, 177],
  [0, 1, 20, 40, 60, 80, 100, 120, 140, 160, 161, 162, 163, 164, 165, 166, 167, 168, 169, 170, 171, 172, 173, 174, 175, 176, 177, 178],
  [0, 1, 20, 40, 60, 80, 101, 121, 141, 161, 162, 163, 164, 165, 166, 167, 168, 169, 170, 171, 172, 173, 174, 175, 176, 177, 178, 179]]

def witness : List ℕ := [0, 1, 5, 10, 18, 26, 34, 42, 50, 58, 66, 74, 77, 78, 80, 81]

theorem cmp_ruler (Ht : ∀ i < 98, okRuler 46 (82 + i) (rulerTab.getD i []) = true) (L : ℕ)
    (hL : 82 ≤ L) : ∃ C : Finset ℕ, IsCompleteRuler C L ∧ 8 * C.card ≤ L + 46 := by
  by_cases h : L < 180
  · have h1 := Ht (L - 82) (by omega)
    rw [show 82 + (L - 82) = L by omega] at h1
    exact ⟨_, okRuler_sound h1⟩
  · exact big_ruler L (by omega)

theorem final (H : ∀ j < 48, slice 48 j = true) (Hq : qrec 40 1 256 1 1 0 0 0 = true)
    (Ht : ∀ i < 98, okRuler 46 (82 + i) (rulerTab.getD i []) = true)
    (Hw : okRuler 47 81 witness = true) :
    IsGreatest {L : ℕ | ∃ R : Finset ℕ, IsPerfectRuler R L ∧ SegmentsAtMost 8 R L} 81 := by
  constructor
  · refine ⟨witness.toFinset, ⟨(okRuler_sound Hw).1, fun R' hR' => ?_⟩, ?_⟩
    · have h1 := no15 H hR'
      have h2 : witness.toFinset.card = 16 := by decide
      omega
    · unfold SegmentsAtMost witness
      decide
  · rintro L ⟨R, ⟨hc, hmin⟩, hseg⟩
    by_contra hL
    obtain ⟨C, hC, hCc⟩ := cmp_ruler Ht L (by omega)
    have h1 := hmin C hC
    have h2 := deficit Hq hc hseg (by omega)
    omega

/-! ### The kernel computations -/

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem sl_all : ∀ j < 48, slice 48 j = true := by
  intro j hj
  interval_cases j <;> decide +kernel

set_option maxRecDepth 100000 in
theorem qrec_ok : qrec 40 1 256 1 1 0 0 0 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem tab_ok : ∀ i < 98, okRuler 46 (82 + i) (rulerTab.getD i []) = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem wit_ok : okRuler 47 81 witness = true := by decide +kernel

end RS

theorem OMA.solution : type_of% @OMA.S_oeis_a104310.main := by
  exact RS.final RS.sl_all RS.qrec_ok RS.tab_ok RS.wit_ok
