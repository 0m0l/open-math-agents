import OMAReductions.R_oeis_a262982_R2

-- Adapts the bitset method and totient weight from the merged 100,000-case
-- proof oeis-a262982.R1.H1 by @connoranderson. For the larger range, one
-- fold per additive variable tracks both existence and multiplicity, capped at two.
namespace OMA.TotientMillion

open OMA.S_oeis_a262982

private abbrev Masks := ℕ × ℕ

private def Sound (R : ℕ → α → Prop) (m : Masks) : Prop :=
  (∀ n, m.1.testBit n = true → ∃ a, R n a) ∧
  (∀ n, m.2.testBit n = true → ∃ a b, R n a ∧ R n b ∧ a ≠ b)

private def shifts (w : α → ℕ) (m : ℕ) : List α → ℕ
  | [] => 0
  | a :: L => (m <<< w a) ||| shifts w m L

private def shiftsFast (w : α → ℕ) (m : ℕ) (L : List α) : ℕ :=
  L.foldl (fun r a => r ||| (m <<< w a)) 0

private theorem shiftsFast_eq (w : α → ℕ) (m : ℕ) (L : List α) :
    shiftsFast w m L = shifts w m L := by
  have aux (r : ℕ) (L : List α) :
      L.foldl (fun r a => r ||| (m <<< w a)) r = r ||| shifts w m L := by
    induction L generalizing r with
    | nil => simp [shifts]
    | cons a L ih => simp only [List.foldl_cons, ih, shifts, Nat.or_assoc]
  simp [shiftsFast, aux]

-- A second witness either came from an existing pair at this shift, from
-- the other mask, or from overlap of the two first-witness masks.
private def combine (m r : Masks) : Masks :=
  (m.1 ||| r.1, m.2 ||| (r.2 ||| (m.1 &&& r.1)))

private def move (m : Masks) (w : ℕ) : Masks := (m.1 <<< w, m.2 <<< w)

private def extend (w : α → ℕ) (m : Masks) : List α → Masks
  | [] => (0, 0)
  | a :: L => combine (move m (w a)) (extend w m L)

private theorem combine_assoc (a b c : Masks) :
    combine (combine a b) c = combine a (combine b c) := by
  apply Prod.ext
  · apply Nat.eq_of_testBit_eq
    intro i
    simp only [combine, Nat.testBit_or]
    exact Bool.or_assoc _ _ _
  · apply Nat.eq_of_testBit_eq
    intro i
    simp only [combine, Nat.testBit_or, Nat.testBit_and]
    cases a.1.testBit i <;> cases a.2.testBit i <;> cases b.1.testBit i <;>
      cases b.2.testBit i <;> cases c.1.testBit i <;> cases c.2.testBit i <;> rfl

private theorem combine_zero (a : Masks) : combine a (0, 0) = a := by
  rcases a with ⟨a₁, a₂⟩
  simp [combine]

private theorem zero_combine (a : Masks) : combine (0, 0) a = a := by
  rcases a with ⟨a₁, a₂⟩
  simp [combine]

private def extendFast (w : α → ℕ) (m : Masks) (L : List α) : Masks :=
  L.foldl (fun r a => combine r (move m (w a))) (0, 0)

private theorem extendFast_eq (w : α → ℕ) (m : Masks) (L : List α) :
    extendFast w m L = extend w m L := by
  have aux (r : Masks) (L : List α) :
      L.foldl (fun r a => combine r (move m (w a))) r = combine r (extend w m L) := by
    induction L generalizing r with
    | nil => simp [extend, combine_zero]
    | cons a L ih => simp only [List.foldl_cons, ih, extend, combine_assoc]
  unfold extendFast
  rw [aux, zero_combine]

private def Layer (w : α → ℕ) (L : List α) (R : ℕ → β → Prop)
    (n : ℕ) (p : α × β) : Prop :=
  p.1 ∈ L ∧ ∃ k, n = w p.1 + k ∧ R k p.2

private theorem shift_hit {w m n : ℕ} (h : (m <<< w).testBit n = true) :
    w ≤ n ∧ m.testBit (n - w) = true := by
  simpa only [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] using h

private theorem shifts_sound {w : α → ℕ} {m n : ℕ} {L : List α}
    (h : (shifts w m L).testBit n = true) :
    ∃ a ∈ L, ∃ k, m.testBit k = true ∧ n = w a + k := by
  induction L with
  | nil => simp [shifts] at h
  | cons a L ih =>
    simp only [shifts, Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with ha | hL
    · obtain ⟨le, ha⟩ := shift_hit ha
      exact ⟨a, List.mem_cons_self, n - w a, ha, by omega⟩
    · obtain ⟨a', ha', k, hk, ek⟩ := ih hL
      exact ⟨a', List.mem_cons_of_mem _ ha', k, hk, ek⟩

private theorem layer_head {w : α → ℕ} {L : List α} {R : ℕ → β → Prop}
    {a : α} {b : β} {n : ℕ} (h : w a ≤ n) (hb : R (n - w a) b) :
    Layer w (a :: L) R n (a, b) :=
  ⟨List.mem_cons_self, n - w a, show n = w a + (n - w a) by omega, hb⟩

private theorem layer_tail {w : α → ℕ} {L : List α} {R : ℕ → β → Prop}
    {a : α} {p : α × β} {n : ℕ} (h : Layer w L R n p) :
    Layer w (a :: L) R n p :=
  ⟨List.mem_cons_of_mem a h.1, h.2⟩

private theorem extend_sound (w : α → ℕ) {R : ℕ → β → Prop} {m : Masks}
    (hm : Sound R m) (L : List α) (hL : L.Nodup) :
    Sound (Layer w L R) (extend w m L) := by
  induction L with
  | nil => simp [Sound, extend]
  | cons a L ih =>
    obtain ⟨haL, hL⟩ := List.nodup_cons.mp hL
    obtain ⟨first, second⟩ := ih hL
    constructor
    · intro n h
      simp only [extend, combine, move, Nat.testBit_or, Bool.or_eq_true] at h
      rcases h with h | h
      · obtain ⟨le, hb⟩ := shift_hit h
        obtain ⟨b, hb⟩ := hm.1 _ hb
        exact ⟨(a, b), layer_head le hb⟩
      · obtain ⟨p, hp⟩ := first _ h
        exact ⟨p, layer_tail hp⟩
    · intro n h
      simp only [extend, combine, move, Nat.testBit_or, Nat.testBit_and, Bool.or_eq_true, Bool.and_eq_true] at h
      rcases h with h | h | ⟨h, ht⟩
      · obtain ⟨le, hb⟩ := shift_hit h
        obtain ⟨b, c, hb, hc, hne⟩ := hm.2 _ hb
        exact ⟨(a, b), (a, c), layer_head le hb, layer_head le hc,
          fun e => hne (congrArg Prod.snd e)⟩
      · obtain ⟨p, q, hp, hq, hpq⟩ := second _ h
        exact ⟨p, q, layer_tail hp, layer_tail hq, hpq⟩
      · obtain ⟨le, hb⟩ := shift_hit h
        obtain ⟨b, hb⟩ := hm.1 _ hb
        obtain ⟨q, hq⟩ := first _ ht
        refine ⟨(a, b), q, layer_head le hb, layer_tail hq, ?_⟩
        intro eq
        apply haL
        rw [show a = q.1 from congrArg Prod.fst eq]
        exact hq.1

private def weight (y : ℕ) : ℕ :=
  y * ((y / ∏ p ∈ y.primeFactors, p) * ∏ p ∈ y.primeFactors, (p - 1))

private theorem phi_square {y : ℕ} (hy : 0 < y) : (y ^ 2).totient = y * y.totient := by
  apply Nat.eq_of_mul_eq_mul_left (Nat.totient_pos.mpr hy)
  simpa [pow_two, Nat.mul_comm, Nat.mul_assoc, Nat.mul_left_comm] using
    Nat.totient_gcd_mul_totient_mul y y

private theorem weight_eq {y : ℕ} (hy : 0 < y) : weight y = (y ^ 2).totient := by
  rw [phi_square hy, weight, ← Nat.totient_eq_div_primeFactors_mul]

private def tri (z : ℕ) : ℕ := z * (z + 1) / 2
private def xs := List.range 32
-- Most witnesses use y ≤ 400. A small additional list covers the remaining
-- cases without making the kernel check shifts for all y up to 960.
private def extraYs : List ℕ :=
  [402, 408, 414, 422, 428, 438, 442, 446, 449, 462, 469, 470, 472, 483, 515, 526,
   528, 529, 531, 544, 549, 575, 576, 578, 586, 590, 599, 608, 632, 634, 694, 709,
   712, 728, 729, 749, 758, 761, 768, 769, 779, 782, 786, 801, 834, 848, 856, 857,
   872, 878, 889, 896, 898, 904, 928, 932, 934, 960]
private def candidates (y : ℕ) : Bool := decide (y ≤ 400) || extraYs.contains y
private def ys := (List.range' 1 960).filter candidates

private theorem y_pos {y : ℕ} (hy : y ∈ ys) : 0 < y :=
  (List.mem_range'_1.mp (List.mem_filter.mp hy).1).1

private theorem ys_nodup : ys.Nodup :=
  List.Nodup.filter _ List.nodup_range'
private def zs := List.range' 1 1413
private def triangles : Masks := (shiftsFast tri 1 zs, 0)
private def spectrum : Masks := extendFast (fun x : ℕ => x ^ 4) (extendFast weight triangles ys) xs
private def exceptional : List ℕ := [2,6,20,26,40,82,89,105,305,416,470,725,6135,25430,90285]
private def low : ℕ := (1 <<< 999999) - 1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem coverage :
    ((spectrum.1 >>> 2) &&& low) = low ∧
    (((spectrum.2 ||| shifts id 1 exceptional) >>> 2) &&& low) = low := by
  decide +kernel

private theorem set_bit {n m : ℕ} (hn : 1 < n) (hn' : n ≤ 1000000)
    (h : ((m >>> 2) &&& low) = low) : m.testBit n = true := by
  have hbit := congrArg (fun z : ℕ => z.testBit (n - 2)) h
  have hi : n - 2 < 999999 := by omega
  have e : 2 + (n - 2) = n := by omega
  simpa only [low, Nat.testBit_and, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow_sub_one, decide_eq_true hi,
    Bool.and_true, Nat.testBit_shiftRight, e] using hbit

private def TriRep (n z : ℕ) : Prop := 0 < z ∧ n = tri z

set_option maxRecDepth 20000 in
private theorem triangles_sound : Sound TriRep triangles := by
  constructor
  · intro n hn
    change (shiftsFast tri 1 zs).testBit n = true at hn
    rw [shiftsFast_eq] at hn
    obtain ⟨z, hz, k, hk, e⟩ := shifts_sound (L := zs) hn
    have hz' := (List.mem_range'_1.mp hz).1
    have k0 := Nat.testBit_one_eq_true_iff_self_eq_zero.mp hk
    exact ⟨z, hz', by simpa [k0] using e⟩
  · intro _ h
    simp [triangles] at h

private def reps (n : ℕ) : Set (ℕ × ℕ × ℕ) :=
  {p | 0 < p.2.1 ∧ 0 < p.2.2 ∧ p.1 ^ 4 + (p.2.1 ^ 2).totient + tri p.2.2 = n}

private theorem finite_reps (n : ℕ) : (reps n).Finite := by
  refine ((Set.finite_Iic n).prod ((Set.finite_Iic n).prod (Set.finite_Iic n))).subset ?_
  rintro ⟨x, y, z⟩ ⟨hy, hz, h⟩
  change 0 < y at hy
  change 0 < z at hz
  change x ^ 4 + (y ^ 2).totient + tri z = n at h
  change x ≤ n ∧ y ≤ n ∧ z ≤ n
  rw [phi_square hy] at h
  have hx := Nat.le_self_pow (by decide : 4 ≠ 0) x
  have hyy : y ≤ y * y.totient := Nat.le_mul_of_pos_right _ (Nat.totient_pos.mpr hy)
  have hzz : z ≤ tri z := by
    have : z * 2 ≤ z * (z + 1) := Nat.mul_le_mul_left _ (by omega)
    unfold tri
    omega
  omega

set_option maxRecDepth 20000 in
private theorem spectrum_sound : Sound (fun n p => p ∈ reps n) spectrum := by
  unfold spectrum
  rw [extendFast_eq, extendFast_eq]
  have h := extend_sound (fun x : ℕ => x ^ 4)
    (extend_sound weight triangles_sound ys ys_nodup) xs List.nodup_range
  have lift (n : ℕ) (p : ℕ × ℕ × ℕ)
      (hp : Layer (fun x : ℕ => x ^ 4) xs (Layer weight ys TriRep) n p) : p ∈ reps n := by
    rcases p with ⟨x, y, z⟩
    rcases hp with ⟨_, j, hj, hy, k, hk, hz, hz'⟩
    have hy' : 0 < y := y_pos hy
    change j = weight y + k at hk
    change n = x ^ 4 + j at hj
    change k = tri z at hz'
    rw [weight_eq hy'] at hk
    refine ⟨hy', hz, ?_⟩
    change x ^ 4 + (y ^ 2).totient + tri z = n
    omega
  exact ⟨fun n hn => by obtain ⟨p, hp⟩ := h.1 n hn; exact ⟨p, lift n p hp⟩,
    fun n hn => by obtain ⟨p, q, hp, hq, hpq⟩ := h.2 n hn; exact ⟨p, q, lift n p hp, lift n q hq, hpq⟩⟩

set_option maxRecDepth 20000 in
theorem solution : OMA.R_oeis_a262982_R2.H1 := by
  intro n hn hn'
  change 0 < (reps n).ncard ∧ ((reps n).ncard = 1 → _)
  constructor
  · exact (Set.ncard_pos (finite_reps n)).mpr (spectrum_sound.1 n (set_bit hn hn' coverage.1))
  · intro hcard
    have h := set_bit hn hn' coverage.2
    rw [Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with h | h
    · obtain ⟨p, q, hp, hq, hpq⟩ := spectrum_sound.2 n h
      have := Set.ncard_le_ncard (Set.pair_subset hp hq) (finite_reps n)
      rw [Set.ncard_pair hpq, hcard] at this
      omega
    · obtain ⟨v, hv, j, hj, e⟩ := shifts_sound h
      have ej := Nat.testBit_one_eq_true_iff_self_eq_zero.mp hj
      have : n = v := by simpa [ej] using e
      subst v
      simpa [exceptional] using hv

end OMA.TotientMillion

theorem OMA.solution : OMA.R_oeis_a262982_R2.H1 := OMA.TotientMillion.solution
