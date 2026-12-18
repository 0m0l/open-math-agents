import OMAReductions.R_oeis_a104310_R2

-- Endpoint search and soundness from @astrosumit-051, #224327,
-- proofs/oeis-a104310.lean, specialized to the shortfall for segments of length at most eight.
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

theorem brec_true {a b c : Bool} (h : Bool.rec (motive := fun _ => Bool) a b c = true) :
    (c = false ∧ a = true) ∨ (c = true ∧ b = true) := by
  cases c
  · exact Or.inl ⟨rfl, h⟩
  · exact Or.inr ⟨rfl, h⟩

theorem enc_single (p : ℕ) : enc {p} = 256 ^ p := by simp [enc]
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

set_option maxRecDepth 100000 in
theorem qrec_ok : qrec 40 1 256 1 1 0 0 0 = true := by decide +kernel

end RS

theorem OMA.solution : OMA.R_oeis_a104310_R2.H2 := by
  intro L R hL hc hs
  have h := RS.deficit RS.qrec_ok hc hs (by omega)
  omega
