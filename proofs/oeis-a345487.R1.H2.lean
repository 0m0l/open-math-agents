import OMAReductions.R_oeis_a345487_R1


namespace OMA.S_oeis_a345487

open PowerSeries

def sqs (l : List ℕ) : ℕ := (l.map (· ^ 2)).sum

def noninc : List ℕ → Bool
  | a :: b :: t => Nat.ble b a && noninc (b :: t)
  | _ => true

lemma noninc_spec : ∀ l : List ℕ, noninc l = true → l.Pairwise (· ≥ ·)
  | a :: b :: t, h => by
    simp only [noninc, Bool.and_eq_true, Nat.ble_eq] at h
    have ih := noninc_spec _ h.2
    refine .cons (fun x hx => ?_) ih
    rcases List.mem_cons.1 hx with rfl | hx
    exacts [h.1, le_trans (List.rel_of_pairwise_cons ih hx) h.1]
  | [], _ | [_], _ => by simp

def allDiffer : List (List ℕ) → Bool
  | [] => true
  | l :: ls => ls.all (fun m => !(l == m)) && allDiffer ls

lemma allDiffer_spec : ∀ ls : List (List ℕ), allDiffer ls = true → ls.Nodup
  | [], _ => List.nodup_nil
  | l :: ls, h => by
    simp only [allDiffer, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true',
      beq_eq_false_iff_ne] at h
    exact List.nodup_cons.2 ⟨fun hl => h.1 l hl rfl, allDiffer_spec ls h.2⟩

def valid (n : ℕ) (l : List ℕ) : Bool :=
  l.length == 7 && l.all (fun x => Nat.ble 1 x) && sqs l == n && noninc l

def okGroup (n : ℕ) (ls : List (List ℕ)) : Bool :=
  ls.length == 10 && ls.all (valid n) && allDiffer ls

def toSym (l : List ℕ) : Sym ℕ 7 :=
  if h : l.length = 7 then Sym.mk (l : Multiset ℕ) (by simpa using h)
  else Sym.replicate 7 0

lemma toSym_val {l : List ℕ} (h : l.length = 7) :
    ((toSym l : Sym ℕ 7) : Multiset ℕ) = (l : Multiset ℕ) := by
  unfold toSym
  rw [dif_pos h]
  rfl

lemma lb {n : ℕ} {ι : Type} (s : Finset ι) (f : ι → List ℕ)
    (hv : ∀ i ∈ s, ((f i).length = 7 ∧ ∀ x ∈ f i, 1 ≤ x) ∧ sqs (f i) = n)
    (hi : ∀ i ∈ s, ∀ j ∈ s, (f i : Multiset ℕ) = f j → i = j) : s.card ≤ ways n := by
  refine Finset.card_le_card_of_injOn (toSym ∘ f) (fun i h => ?_) fun i h j h' e => hi i h j h'
    (by rw [← toSym_val (hv i h).1.1, ← toSym_val (hv j h').1.1]; exact congrArg Subtype.val e)
  obtain ⟨⟨h9, hpos⟩, hsum⟩ := hv i h
  rw [Finset.mem_coe, Function.comp_apply, Finset.mem_filter, toSym_val h9, Multiset.map_coe,
    Multiset.sum_coe, Finset.mem_sym_iff]
  refine ⟨fun x hx => ?_, hsum⟩
  have hx' : x ∈ ((toSym (f i) : Sym ℕ 7) : Multiset ℕ) := hx
  rw [toSym_val h9, Multiset.mem_coe] at hx'
  have : x ^ 2 ≤ sqs (f i) := List.le_sum_of_mem (List.mem_map_of_mem hx')
  have : x ≤ x ^ 2 := Nat.le_self_pow (by norm_num) x
  exact Finset.mem_Icc.2 ⟨hpos x hx', by omega⟩

lemma ways_ge_of_okGroup {n : ℕ} {ls : List (List ℕ)} (h : okGroup n ls = true) :
    10 ≤ ways n := by
  simp only [okGroup, valid, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, Nat.ble_eq] at h
  obtain ⟨⟨hlen, hall⟩, hnd⟩ := h
  rw [← hlen, ← List.toFinset_card_of_nodup (allDiffer_spec ls hnd)]
  exact lb _ id (fun l hl => (hall l (List.mem_toFinset.1 hl)).1) fun a ha b hb e =>
    List.Perm.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h2 h1)
      (noninc_spec _ (hall a (List.mem_toFinset.1 ha)).2)
      (noninc_spec _ (hall b (List.mem_toFinset.1 hb)).2) (Multiset.coe_eq_coe.1 e)

def sr : ℕ → ℕ → ℕ → ℕ → List ℕ → List (List ℕ) → List (List ℕ)
  | f + 1, k + 1, a + 1, r, p, c =>
    sr f (k + 1) a r p (if c.length < 10 ∧ (a + 1) ^ 2 + k ≤ r ∧ r ≤ (k + 1) * (a + 1) ^ 2 then
      sr f k (a + 1) (r - (a + 1) ^ 2) (p ++ [a + 1]) c else c)
  | _, 0, _, r, p, c => if r = 0 then p :: c else c
  | _, _, _, _, _, c => c

def chk : ℕ → ℕ → Bool
  | _, 0 => true
  | n, t + 1 => okGroup n (sr 99 7 42 n [] []) && chk (n + 1) t

lemma chk_spec : ∀ t n, chk n t = true → ∀ m, n ≤ m → m < n + t → 10 ≤ ways m := by
  intro t
  induction t with
  | zero => intro n _ m h1 h2; omega
  | succ t ih =>
    intro n h m h1 h2
    simp only [chk, Bool.and_eq_true] at h
    rcases h1.eq_or_lt with rfl | h1
    exacts [ways_ge_of_okGroup h.1, ih (n + 1) h.2 m h1 (by omega)]

theorem c0 : chk 93 200 = true := by decide +kernel
theorem c1 : chk 293 200 = true := by decide +kernel
theorem c2 : chk 493 200 = true := by decide +kernel
theorem c3 : chk 693 200 = true := by decide +kernel
theorem c4 : chk 893 200 = true := by decide +kernel
theorem c5 : chk 1093 200 = true := by decide +kernel
theorem c6 : chk 1293 200 = true := by decide +kernel
theorem c7 : chk 1493 200 = true := by decide +kernel
theorem c8 : chk 1693 149 = true := by decide +kernel

lemma mid (n : ℕ) (h1 : 93 ≤ n) (h2 : n < 1842) : 10 ≤ ways n := by
  by_cases h : n < 293
  · exact chk_spec 200 93 c0 n (by omega) h
  by_cases h : n < 493
  · exact chk_spec 200 293 c1 n (by omega) h
  by_cases h : n < 693
  · exact chk_spec 200 493 c2 n (by omega) h
  by_cases h : n < 893
  · exact chk_spec 200 693 c3 n (by omega) h
  by_cases h : n < 1093
  · exact chk_spec 200 893 c4 n (by omega) h
  by_cases h : n < 1293
  · exact chk_spec 200 1093 c5 n (by omega) h
  by_cases h : n < 1493
  · exact chk_spec 200 1293 c6 n (by omega) h
  by_cases h : n < 1693
  · exact chk_spec 200 1493 c7 n (by omega) h
  exact chk_spec 149 1693 c8 n (by omega) h2

def gen : ℕ → ℕ → ℕ → List (List ℕ)
  | 0, _, n => if n = 0 then [[]] else []
  | p + 1, M, n => (List.range M).flatMap (fun i =>
      if (i + 1) ^ 2 ≤ n then (gen p (i + 1) (n - (i + 1) ^ 2)).map (fun l => (i + 1) :: l)
      else [])

lemma mem_gen : ∀ (p M n : ℕ) (l : List ℕ), l.length = p → l.Pairwise (· ≥ ·) →
    (∀ x ∈ l, 1 ≤ x ∧ x ≤ M) → sqs l = n → l ∈ gen p M n := by
  intro p
  induction p with
  | zero =>
    intro M n l hl _ _ hs
    have : l = [] := List.eq_nil_of_length_eq_zero hl
    subst this
    simp only [sqs, List.map_nil, List.sum_nil] at hs
    subst hs
    simp [gen]
  | succ p ih =>
    intro M n l hl hpw hb hs
    match l, hl with
    | x :: rest, hl =>
      have hlen : rest.length = p := by simpa using hl
      rw [List.pairwise_cons] at hpw
      have hx := hb x (List.mem_cons_self ..)
      have hrest : ∀ y ∈ rest, 1 ≤ y ∧ y ≤ x := fun y hy =>
        ⟨(hb y (List.mem_cons_of_mem _ hy)).1, hpw.1 y hy⟩
      have hs' : x ^ 2 + sqs rest = n := by simpa [sqs] using hs
      have hmem := ih x (n - x ^ 2) rest hlen hpw.2 hrest (by omega)
      simp only [gen, List.mem_flatMap, List.mem_range]
      refine ⟨x - 1, by omega, ?_⟩
      rw [show x - 1 + 1 = x by omega, if_pos (by omega)]
      exact List.mem_map.mpr ⟨rest, hmem, rfl⟩

lemma ways_le_gen {n : ℕ} (hn : n < 93) : ways n ≤ (gen 7 9 n).length := by
  unfold ways
  calc _ ≤ (gen 7 9 n).toFinset.card := by
        apply Finset.card_le_card_of_injOn
          (fun s : Sym ℕ 7 => (s : Multiset ℕ).sort (· ≥ ·))
        · intro s hs
          rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_sym_iff] at hs
          rw [Finset.mem_coe, List.mem_toFinset]
          have hpos : ∀ y ∈ (s : Multiset ℕ), 1 ≤ y := fun y hy =>
            (Finset.mem_Icc.mp (hs.1 y hy)).1
          apply mem_gen
          · rw [Multiset.length_sort]
            exact Sym.card_coe
          · exact Multiset.pairwise_sort _ _
          · intro x hx
            rw [Multiset.mem_sort] at hx
            have : x ^ 2 ≤ n := hs.2 ▸ Multiset.le_sum_of_mem (Multiset.mem_map_of_mem (· ^ 2) hx)
            exact ⟨hpos x hx, by nlinarith⟩
          · unfold sqs
            rw [← Multiset.sum_coe, ← Multiset.map_coe, Multiset.sort_eq]
            exact hs.2
        · intro s1 _ s2 _ h
          apply Sym.coe_injective
          rw [← Multiset.sort_eq (s1 : Multiset ℕ) (· ≥ ·),
            ← Multiset.sort_eq (s2 : Multiset ℕ) (· ≥ ·)]
          exact congrArg (fun l : List ℕ => (l : Multiset ℕ)) h
    _ ≤ (gen 7 9 n).length := List.toFinset_card_le _

def fillA (r : ℕ) : List ℕ :=
  match r with
  | 0 => [2, 2]
  | 1 => [4, 1]
  | 2 => [1, 1]
  | 4 => [4, 2]
  | 5 => [2, 1]
  | _ => []

def fillB (r : ℕ) : List ℕ :=
  match r with
  | 1 => [7, 4]
  | 2 => [1, 1]
  | 9 => [5, 4]
  | 10 => [3, 1]
  | 17 => [4, 1]
  | 18 => [3, 3]
  | 25 => [4, 3]
  | 26 => [5, 1]
  | _ => []

def fillC (r : ℕ) : List ℕ :=
  match r with
  | 2 => [1, 1]
  | 10 => [3, 1]
  | 18 => [3, 3]
  | 26 => [5, 1]
  | 34 => [5, 3]
  | 42 => [11, 7]
  | 50 => [5, 5]
  | 58 => [7, 3]
  | 66 => [13, 5]
  | 74 => [7, 5]
  | 82 => [9, 1]
  | 90 => [9, 3]
  | 98 => [7, 7]
  | 106 => [9, 5]
  | 114 => [11, 11]
  | 122 => [11, 1]
  | _ => []

def resOk (t x : ℕ) : Bool :=
  if t = 0 then x % 8 == 7 else if t = 1 then x % 32 == 28 else x % 128 == 112

def choice (a b : ℕ) : Option (ℕ × List ℕ) :=
  if fillA ((a + 1 + 7 * (b * b)) % 8) ≠ [] then some (0, fillA ((a + 1 + 7 * (b * b)) % 8))
  else if fillB ((a + 4 + 31 * (b * b)) % 32) ≠ [] then
    some (1, fillB ((a + 4 + 31 * (b * b)) % 32))
  else if fillC ((a + 16 + 127 * (b * b)) % 128) ≠ [] then
    some (2, fillC ((a + 16 + 127 * (b * b)) % 128))
  else none

def choiceOk (a b : ℕ) : Bool :=
  match choice a b with
  | some (t, F) => F.length == 7 - 5 && F.all (fun x => decide (1 ≤ x ∧ x ≤ 13)) &&
      decide (2 ≤ sqs F ∧ sqs F ≤ 242) &&
      resOk t (a + 12800 - b * b % 128 - sqs F)
  | none => false

theorem choiceOk_all : ∀ a < 128, ∀ b < 64, choiceOk a b = true := by decide +kernel

lemma sq_mod128 (B : ℕ) : B ^ 2 % 128 = (B % 64) * (B % 64) % 128 := by
  obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < 64 ∧ B = 64 * q + r :=
    ⟨B / 64, B % 64, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod B 64).symm⟩
  have h1 : (64 * q + r) % 64 = r := by omega
  rw [h1]
  have e : (64 * q + r) ^ 2 = 128 * (32 * q * q + q * r) + r * r := by ring
  rw [e]
  generalize 32 * q * q + q * r = x
  generalize r * r = y
  omega

lemma three_sq8 (x y z : ℕ) : (x ^ 2 + y ^ 2 + z ^ 2) % 8 ≠ 7 := by
  intro h
  have key : ∀ a b c : ZMod 8, a ^ 2 + b ^ 2 + c ^ 2 ≠ 7 := by decide
  apply key x y z
  have : ((x ^ 2 + y ^ 2 + z ^ 2 : ℕ) : ZMod 8) = ((7 : ℕ) : ZMod 8) :=
    (ZMod.natCast_eq_natCast_iff' _ _ 8).mpr (by rw [h])
  push_cast at this
  exact this

lemma sq_mod4 (x : ℕ) : x ^ 2 % 4 = x % 2 := by
  obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < 2 ∧ x = 2 * q + r :=
    ⟨x / 2, x % 2, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod x 2).symm⟩
  have e : (2 * q + r) ^ 2 = 4 * (q * q + q * r) + r * r := by ring
  rw [e]
  have h1 : (2 * q + r) % 2 = r := by omega
  rw [h1]
  generalize q * q + q * r = w
  interval_cases r <;> omega

lemma step {M R : ℕ} (H : ∀ x y z : ℕ, (x ^ 2 + y ^ 2 + z ^ 2) % M ≠ R) (x y z : ℕ) :
    (x ^ 2 + y ^ 2 + z ^ 2) % (4 * M) ≠ 4 * R := by
  intro h
  have h4 := Nat.mod_mul_right_mod (x ^ 2 + y ^ 2 + z ^ 2) 4 M
  rw [h] at h4
  have h2 : x % 2 = 0 ∧ y % 2 = 0 ∧ z % 2 = 0 := by
    have hx := sq_mod4 x
    have hy := sq_mod4 y
    have hz := sq_mod4 z
    generalize x ^ 2 = X at h4 hx
    generalize y ^ 2 = Y at h4 hy
    generalize z ^ 2 = Z at h4 hz
    omega
  obtain ⟨x', rfl⟩ : ∃ x', x = 2 * x' := ⟨x / 2, by omega⟩
  obtain ⟨y', rfl⟩ : ∃ y', y = 2 * y' := ⟨y / 2, by omega⟩
  obtain ⟨z', rfl⟩ : ∃ z', z = 2 * z' := ⟨z / 2, by omega⟩
  apply H x' y' z'
  have e : (2 * x') ^ 2 + (2 * y') ^ 2 + (2 * z') ^ 2 = 4 * (x' ^ 2 + y' ^ 2 + z' ^ 2) := by
    ring
  rw [e, Nat.mul_mod_mul_left] at h
  omega

lemma not_three {Q : ℕ} (hQ : Q % 8 = 7 ∨ Q % 32 = 28 ∨ Q % 128 = 112) (x y z : ℕ) :
    x ^ 2 + y ^ 2 + z ^ 2 ≠ Q := by
  rintro rfl
  rcases hQ with hQ | hQ | hQ
  exacts [three_sq8 x y z hQ, step three_sq8 x y z hQ, step (step three_sq8) x y z hQ]

lemma four_pos {a b c d Q : ℕ} (h : a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = Q)
    (hQ : Q % 8 = 7 ∨ Q % 32 = 28 ∨ Q % 128 = 112) : 1 ≤ a ∧ 1 ≤ b ∧ 1 ≤ c ∧ 1 ≤ d := by
  refine ⟨Nat.pos_of_ne_zero ?_, Nat.pos_of_ne_zero ?_,
    Nat.pos_of_ne_zero ?_, Nat.pos_of_ne_zero ?_⟩ <;> rintro rfl
  · exact not_three hQ b c d (by rw [← h]; ring)
  · exact not_three hQ a c d (by rw [← h]; ring)
  · exact not_three hQ a b d (by rw [← h]; ring)
  · exact not_three hQ a b c (by rw [← h]; ring)

lemma lag_exists (Q : ℕ) :
    ∃ v : ℕ × ℕ × ℕ × ℕ, v.1 ^ 2 + v.2.1 ^ 2 + v.2.2.1 ^ 2 + v.2.2.2 ^ 2 = Q := by
  obtain ⟨a, b, c, d, h⟩ := Nat.sum_four_squares Q
  exact ⟨(a, b, c, d), h⟩

noncomputable def lag (Q : ℕ) : ℕ × ℕ × ℕ × ℕ := Classical.choose (lag_exists Q)

lemma lag_spec (Q : ℕ) :
    (lag Q).1 ^ 2 + (lag Q).2.1 ^ 2 + (lag Q).2.2.1 ^ 2 + (lag Q).2.2.2 ^ 2 = Q :=
  Classical.choose_spec (lag_exists Q)

def bv (n j : ℕ) : ℕ := Nat.sqrt (n - 242) - j

def fv (n j : ℕ) : List ℕ := ((choice (n % 128) (bv n j % 64)).getD (0, [])).2

def qv (n j : ℕ) : ℕ := n - bv n j ^ 2 - sqs (fv n j)

noncomputable def lv (n j : ℕ) : List ℕ :=
  [(lag (qv n j)).1, (lag (qv n j)).2.1, (lag (qv n j)).2.2.1, (lag (qv n j)).2.2.2, bv n j] ++
    fv n j

lemma arith {n b2 f q a β t : ℕ} (hn : 1842 ≤ n) (hB2 : b2 ≤ n - 242)
    (ha : n % 128 = a) (hβ : b2 % 128 = β) (hf1 : 2 ≤ f) (hf2 : f ≤ 242)
    (hQ : q = n - b2 - f) (hn2 : n < 2 * b2 + 2)
    (hm : resOk t (a + 12800 - β - f) = true) :
    q + b2 + f = n ∧ q < b2 ∧ (q % 8 = 7 ∨ q % 32 = 28 ∨ q % 128 = 112) := by
  unfold resOk at hm
  split_ifs at hm <;> simp only [beq_iff_eq] at hm <;> omega

lemma dom_ineq (B : ℕ) (hB : 31 ≤ B) : (B + 10) ^ 2 + 242 ≤ 2 * B ^ 2 + 2 := by
  have h3 : 31 * B ≤ B * B := Nat.mul_le_mul_right _ hB
  nlinarith

lemma construct (n j : ℕ) (hn : 1842 ≤ n) (hj : j < 10) :
    ((lv n j).length = 7 ∧ ∀ x ∈ lv n j, 1 ≤ x ∧ x ≤ bv n j) ∧ sqs (lv n j) = n ∧
      bv n j ∈ lv n j := by
  have hs1 : Nat.sqrt (n - 242) ^ 2 ≤ n - 242 := Nat.sqrt_le' _
  have hs2 : n - 242 < (Nat.sqrt (n - 242) + 1) ^ 2 := Nat.lt_succ_sqrt' _
  have hs3 : 40 ≤ Nat.sqrt (n - 242) := Nat.le_sqrt'.mpr (by norm_num; omega)
  have hB : bv n j = Nat.sqrt (n - 242) - j := rfl
  generalize hsdef : Nat.sqrt (n - 242) = s at hs1 hs2 hs3 hB
  have hB0 : 31 ≤ bv n j := by omega
  have hB2 : bv n j ^ 2 ≤ n - 242 := le_trans (Nat.pow_le_pow_left (by omega) 2) hs1
  have hok := choiceOk_all (n % 128) (Nat.mod_lt _ (by norm_num)) (bv n j % 64)
    (Nat.mod_lt _ (by norm_num))
  rcases hch : choice (n % 128) (bv n j % 64) with _ | ⟨t, F⟩
  · simp [choiceOk, hch] at hok
  simp only [choiceOk, hch, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
    decide_eq_true_eq] at hok
  obtain ⟨⟨⟨hFl, hFb⟩, hF1, hF2⟩, hmod⟩ := hok
  have hfv : fv n j = F := by simp [fv, hch]
  have hn2 : n < 2 * bv n j ^ 2 + 2 := by
    have h1 : n < (s + 1) ^ 2 + 242 := by omega
    have h2 : (s + 1) ^ 2 ≤ (bv n j + 10) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have h4 := dom_ineq (bv n j) hB0
    linarith
  obtain ⟨hsum, hdom, hQmod⟩ := arith hn hB2 rfl (sq_mod128 (bv n j)) hF1 hF2
    (show qv n j = n - bv n j ^ 2 - sqs F by rw [← hfv]; rfl) hn2 hmod
  have hl := lag_spec (qv n j)
  obtain ⟨ha, hb, hc, hd⟩ := four_pos hl hQmod
  refine ⟨⟨by simp [lv, hfv, hFl], fun x hx => ?_⟩, ?_, by simp [lv]⟩
  · simp only [lv, List.cons_append, List.mem_cons, List.nil_append] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | hx
    iterate 5 exact ⟨by omega, (Nat.pow_le_pow_iff_left two_ne_zero).1 (by omega)⟩
    have := hFb x (hfv ▸ hx)
    omega
  · simp only [lv, sqs, List.map_append, List.sum_append, List.map_cons, List.sum_cons,
      List.map_nil, List.sum_nil, hfv] at hsum ⊢
    omega

lemma big (n : ℕ) (hn : 1842 ≤ n) : 10 ≤ ways n := by
  have hs3 : 40 ≤ Nat.sqrt (n - 242) := Nat.le_sqrt'.mpr (by norm_num; omega)
  refine (Finset.card_range 10).symm.trans_le (lb _ (lv n) (fun j h => ?_) fun j h j' h' e => ?_)
  · obtain ⟨⟨h9, hb⟩, hs, -⟩ := construct n j hn (Finset.mem_range.1 h)
    exact ⟨⟨h9, fun x hx => (hb x hx).1⟩, hs⟩
  · obtain ⟨⟨-, hb1⟩, -, hm1⟩ := construct n j hn (Finset.mem_range.1 h)
    obtain ⟨⟨-, hb2⟩, -, hm2⟩ := construct n j' hn (Finset.mem_range.1 h')
    have p := Multiset.coe_eq_coe.1 e
    have h1 := (hb2 _ (p.subset hm1)).2
    have h2 := (hb1 _ (p.symm.subset hm2)).2
    have := Finset.mem_range.1 h
    have := Finset.mem_range.1 h'
    unfold bv at h1 h2
    omega

def pb (n : ℕ) : Bool :=
  n == 70 || n == 79 || n == 82 || n == 85 || n == 87 || n == 88 || n == 90 || n == 91 || decide (93 ≤ n)

theorem small_check : ∀ n < 93,
    (pb n = true → okGroup n ((gen 7 9 n).take 10) = true) ∧
      (pb n = false → (gen 7 9 n).length < 10) := by
  decide +kernel

theorem mem_S_iff (n : ℕ) : n ∈ S ↔ pb n = true := by
  show 10 ≤ ways n ↔ _
  rcases Nat.lt_or_ge n 93 with h | h
  · obtain ⟨h1, h2⟩ := small_check n h
    cases hp : pb n
    · exact iff_of_false (not_le.2 ((ways_le_gen h).trans_lt (h2 hp))) (by simp)
    · exact iff_of_true (ways_ge_of_okGroup (h1 hp)) rfl
  refine iff_of_true ?_ (by simp [pb, h])
  rcases Nat.lt_or_ge n 1842 with h2 | h2
  · exact mid n h h2
  · exact big n h2

lemma count_pb (t : ℕ) : Nat.count (fun n => pb n = true) (93 + t) = 8 + t := by
  induction t with
  | zero => decide
  | succ t ih =>
    rw [show 93 + (t + 1) = 93 + t + 1 by ring, Nat.count_succ, ih]
    have : pb (93 + t) = true := by simp [pb]
    rw [if_pos this]
    ring

lemma nth_S : Nat.nth (fun m => m ∈ S) = Nat.nth (fun n => pb n = true) := by
  congr 1
  funext n
  exact propext (mem_S_iff n)

lemma a_ge (n : ℕ) (hn : 9 ≤ n) : a n = n + 84 := by
  unfold a
  rw [nth_S]
  have h := Nat.nth_count (p := fun n => pb n = true) (n := 93 + (n - 9)) (by simp [pb])
  rw [count_pb] at h
  rw [show n - 1 = 8 + (n - 9) by omega, h]
  omega

lemma a_small : a 1 = 70 ∧ a 2 = 79 ∧ a 3 = 82 ∧ a 4 = 85 ∧ a 5 = 87 ∧ a 6 = 88 ∧ a 7 = 90 ∧ a 8 = 91 := by
  unfold a
  rw [nth_S]
  have c : ∀ m k : ℕ, pb m = true → Nat.count (fun n => pb n = true) m = k →
      Nat.nth (fun n => pb n = true) k = m := fun m k hm hk => hk ▸ Nat.nth_count hm
  exact ⟨c 70 0 rfl (by decide), c 79 1 rfl (by decide), c 82 2 rfl (by decide), c 85 3 rfl (by decide), c 87 4 rfl (by decide), c 88 5 rfl (by decide), c 90 6 rfl (by decide), c 91 7 rfl (by decide)⟩

theorem gf : PowerSeries.mk (fun n => if n = 0 then (0 : ℤ) else a n) * (X - 1) ^ 2 =
    X * (-X ^ 9 + X ^ 8 - X ^ 7 + X ^ 6 - X ^ 5 - X ^ 4 - 6 * X ^ 2 - 61 * X + 70) := by
  set A : ℤ⟦X⟧ := PowerSeries.mk (fun n => if n = 0 then (0 : ℤ) else a n) with hA
  have e1 : A * (X - 1) ^ 2 = A - A * X ^ 1 - A * X ^ 1 + A * X ^ 2 := by ring
  have e2 : (X : ℤ⟦X⟧) * (-X ^ 9 + X ^ 8 - X ^ 7 + X ^ 6 - X ^ 5 - X ^ 4 - 6 * X ^ 2 - 61 * X + 70) =
      -X ^ 10 + X ^ 9 - X ^ 8 + X ^ 7 - X ^ 6 - X ^ 5 - C 6 * X ^ 3 - C 61 * X ^ 2 + C 70 * X ^ 1 := by
    simp only [map_ofNat]
    ring
  rw [e1, e2]
  ext n
  simp only [map_add, map_sub, map_neg, coeff_X_pow, coeff_mul_X_pow', hA, coeff_mk, coeff_C]
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := a_small
  rcases Nat.lt_or_ge n 11 with hn | hn
  · interval_cases n <;> simp [h1, h2, h3, h4, h5, h6, h7, h8, a_ge]
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 11 := ⟨n - 11, by omega⟩
    simp [a_ge (m + 11) (by omega), a_ge (m + 10) (by omega), a_ge (m + 9) (by omega)]
    omega

end OMA.S_oeis_a345487

theorem OMA.solution : OMA.R_oeis_a345487_R1.H2 := OMA.S_oeis_a345487.gf
