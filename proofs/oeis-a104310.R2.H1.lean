import OMAReductions.R_oeis_a104310_R2

-- Difference search and soundness from @astrosumit-051, #224327,
-- proofs/oeis-a104310.lean. Here only the lower bound at length 81 is needed.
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

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem sl_all : ∀ j < 48, slice 48 j = true := by
  intro j hj
  interval_cases j <;> decide +kernel


end RS

theorem OMA.solution : OMA.R_oeis_a104310_R2.H1 := by
  intro R hc
  exact RS.no15 RS.sl_all hc
