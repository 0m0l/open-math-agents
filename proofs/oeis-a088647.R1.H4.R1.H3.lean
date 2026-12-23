import OMAReductions.R_oeis_a088647_R1_H4_R1
import Mathlib

/-! Fourteen-digit range 70000000000000 to 99999999999999: a wheel over the primes up to 19, rows split modulo 23,
bitset sieve by the primes 29 to 1999, gcd against the primes up to 10^5 for each survivor,
explicit factors for the survivors left after that. -/

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def a088647h4c_rep (q a : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => 2^q * a088647h4c_rep q a n + a

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem a088647h4c_rep_geom (q a n : ℕ) : (2^q-1)*a088647h4c_rep q a n + a = a*2^(q*n) := by
  have hB : 2^q-1+1 = 2^q := Nat.sub_add_cancel (Nat.two_pow_pos q)
  induction n with
  | zero => simp [a088647h4c_rep]
  | succ n ih =>
    rw [a088647h4c_rep, Nat.mul_succ, pow_add, ← mul_assoc, ← ih]
    nlinarith only [congrArg (fun z : ℕ => z*a) hB]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem a088647h4c_rep_scale (q a n : ℕ) : a088647h4c_rep q a n = a * a088647h4c_rep q 1 n := by
  induction n with
  | zero => simp [a088647h4c_rep]
  | succ n ih => rw [a088647h4c_rep,a088647h4c_rep,ih]; ring

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem a088647h4c_rep_eq {q : ℕ} (hq : 0 < q) (a n : ℕ) :
    a088647h4c_rep q a n = a * ((2^(q*n)-1)/(2^q-1)) := by
  have h : 0 < 2^q-1 := by
    have := Nat.pow_lt_pow_right (by decide : 1 < 2) hq
    simpa using Nat.sub_pos_of_lt this
  have H := a088647h4c_rep_geom q 1 n
  simp only [one_mul] at H
  have K : (2^q-1) * a088647h4c_rep q 1 n = 2^(q*n)-1 := by omega
  have hdiv := Nat.eq_div_of_mul_eq_right h.ne' K
  rw [a088647h4c_rep_scale,hdiv]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem a088647h4c_rep_bit {q a n i : ℕ} (hq : 0 < q) (ha : a < 2^q) (hi : i < q*n) :
    (a088647h4c_rep q a n).testBit i = a.testBit (i%q) := by
  induction n generalizing i with
  | zero => simp at hi
  | succ n ih =>
    rw [a088647h4c_rep, Nat.testBit_two_pow_mul_add _ ha]
    by_cases hz : i < q
    · simp [hz,Nat.mod_eq_of_lt hz]
    · have hstep : i-q < q*n := by rw [Nat.mul_succ] at hi; omega
      have he : i-q+q=i := by omega
      rw [if_neg hz, ih hstep]
      conv_rhs => rw [← he, Nat.add_mod, Nat.mod_self, add_zero, Nat.mod_mod]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def a088647h4c_extend (w q a : ℕ) : ℕ := a * ((2^(q*((w+2*q-2)/q)) - 1) / (2^q-1))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem a088647h4c_repeat_bit {w q a i t : ℕ} (hq : 0 < q) (ha : a < 2^q)
    (hi : i < w) (ht : t < q) :
    ((a088647h4c_extend w q a) >>> t).testBit i = a.testBit ((t+i)%q) := by
  have hr := Nat.mod_add_div (w+2*q-2) q
  have hb := Nat.mod_lt (w+2*q-2) hq
  have hbound : t+i < q*((w+2*q-2)/q) := by omega
  rw [Nat.testBit_shiftRight,a088647h4c_extend,← a088647h4c_rep_eq hq,a088647h4c_rep_bit hq ha hbound]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem a088647h4c_ones_bit (w i : ℕ) : (2^w-1).testBit i = decide (i < w) := by
  have h := Nat.testBit_two_pow_sub_succ (x := 0) (n := w) (by positivity) i
  simpa using h

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def a088647h4c_bitMask {α : Type} (g : α → ℕ) : List α → ℕ
  | [] => 0
  | a::as => 2^(g a) ||| a088647h4c_bitMask g as

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem a088647h4c_bitMask_bit {α : Type} (g : α → ℕ) (as : List α) (i : ℕ) :
    (a088647h4c_bitMask g as).testBit i = true ↔ ∃ a ∈ as, g a = i := by
  induction as with
  | nil => simp [a088647h4c_bitMask]
  | cons a as ih =>
    simp only [a088647h4c_bitMask,Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq,ih]
    constructor
    · rintro (h|⟨b,hb,h⟩)
      · exact ⟨a,List.mem_cons_self,h⟩
      · exact ⟨b,List.mem_cons_of_mem _ hb,h⟩
    · rintro ⟨b,hb,h⟩
      rcases List.mem_cons.mp hb with rfl|hb
      · exact Or.inl h
      · exact Or.inr ⟨b,hb,h⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def a088647h4c_ix (b q inv x : ℕ) : ℕ := (q - (x*b*inv)%q)%q
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def a088647h4c_block (b q inv : ℕ) (xs : List ℕ) : ℕ := (2^q-1) ^^^ a088647h4c_bitMask (a088647h4c_ix b q inv) xs

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem a088647h4c_block_lt {q : ℕ} (hq : 0 < q) (b inv : ℕ) (xs : List ℕ) :
    a088647h4c_block b q inv xs < 2^q := by
  apply Nat.lt_pow_two_of_testBit
  intro i hi
  have hn : (a088647h4c_bitMask (a088647h4c_ix b q inv) xs).testBit i ≠ true := by
    intro h
    obtain ⟨x,hx,he⟩ := (a088647h4c_bitMask_bit _ _ _).mp h
    have hm := Nat.mod_lt (q-(x*b*inv)%q) hq
    unfold a088647h4c_ix at he
    omega
  have hf : (a088647h4c_bitMask (a088647h4c_ix b q inv) xs).testBit i = false := Bool.eq_false_iff.mpr hn
  simp [a088647h4c_block,a088647h4c_ones_bit,hf,show ¬ i<q by omega]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem a088647h4c_residue_eq {b M first t q inv x : ℕ} (hq : 0 < q)
    (hinv : M*inv%q=1) (hx : a088647h4c_ix b q inv x = (first*inv%q+t)%q) :
    (x*b+(first+M*t))%q=0 := by
  have hr : ((x*b+(first+M*t))*inv)%q = ((x*b*inv)%q + (first*inv%q+t)%q)%q := by
    rw [show (x*b+(first+M*t))*inv = x*b*inv+(first*inv+(M*inv)*t) by ring]
    rw [Nat.add_mod (x*b*inv),Nat.add_mod (first*inv),Nat.mul_mod (M*inv), hinv, one_mul]
    simp only [Nat.mod_mod, Nat.add_mod_mod]
  have he : ((x*b*inv)%q + (first*inv%q+t)%q)%q=0 := by
    rw [← hx,a088647h4c_ix,Nat.add_mod_mod]
    rw [Nat.add_sub_of_le (Nat.mod_lt _ hq).le,Nat.mod_self]
  have z : (((x*b+(first+M*t))*inv)*M)%q=0 := by rw [Nat.mul_mod,hr,he,zero_mul,Nat.zero_mod]
  rw [show (x*b+(first+M*t))*inv*M=(x*b+(first+M*t))*(M*inv) by ring,Nat.mul_mod,hinv,mul_one,Nat.mod_mod] at z
  exact z

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def a088647h4c_extendWheel (b M q : ℕ) (xs acc : List ℕ) : List ℕ :=
  acc.flatMap fun a => ((List.range q).map fun i => a+M*i).filter fun z =>
    xs.all fun x => (x*b+z)%q != 0

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem a088647h4c_liftMod (m M q : ℕ) : m%(M*q) = m%M + M*(m/M%q) := by
  have h := Nat.mod_add_div m M
  have h' := Nat.mod_add_div (m/M) q
  have he : m = (m%M + M*(m/M%q))+(M*q)*(m/M/q) := by
    calc
      m = m%M + M*(m/M) := h.symm
      _ = m%M + M*(m/M%q + q*(m/M/q)) := congrArg (fun z => m%M + M*z) h'.symm
      _ = _ := by ring
  by_cases hM : M=0
  · simp [hM]
  by_cases hq : q=0
  · subst q; simpa using h.symm
  have hb : m%M + M*(m/M%q) < M*q := by
    have hl := Nat.mod_lt m (Nat.pos_of_ne_zero hM)
    have ht := Nat.mod_lt (m/M) (Nat.pos_of_ne_zero hq)
    have hmul := Nat.mul_le_mul_left M (show m/M%q+1≤q by omega)
    rw [Nat.mul_succ] at hmul
    omega
  nth_rw 1 [he]
  rw [Nat.add_comm (m%M+M*(m/M%q)), Nat.mul_add_mod, Nat.mod_eq_of_lt hb]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem a088647h4c_mod_prod (v M q : ℕ) : v%(M*q)%q=v%q :=
  Nat.mod_mod_of_dvd _ (dvd_mul_left q M)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def a088647h4c_wheel : List ℕ → ℕ → List ℕ → ℕ → List ℕ → ℕ × List ℕ
  | [], _, _, M, acc => (M,acc)
  | q::qs,b,xs,M,acc => a088647h4c_wheel qs b xs (M*q) (a088647h4c_extendWheel b M q xs acc)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem a088647h4c_wheel_mem (ps : List ℕ) (b m M : ℕ) (xs acc : List ℕ)
    (hp : ∀ q ∈ ps, 0 < q)
    (hm : ∀ q ∈ ps, ∀ x ∈ xs, (x*b+m)%q ≠ 0)
    (hacc : m%M ∈ acc) : m%(a088647h4c_wheel ps b xs M acc).1 ∈ (a088647h4c_wheel ps b xs M acc).2 := by
  induction ps generalizing M acc with
  | nil => exact hacc
  | cons q qs ih =>
    have hq : 0 < q := hp q List.mem_cons_self
    apply ih (M*q) (a088647h4c_extendWheel b M q xs acc)
    · exact fun a ha => hp a (List.mem_cons_of_mem _ ha)
    · exact fun a ha => hm a (List.mem_cons_of_mem _ ha)
    · refine List.mem_flatMap.mpr ⟨m%M,hacc,List.mem_filter.mpr ⟨?_,?_⟩⟩
      · refine List.mem_map.mpr ⟨m/M%q,List.mem_range.mpr (Nat.mod_lt _ hq),?_⟩
        exact (a088647h4c_liftMod m M q).symm
      · apply List.all_eq_true.mpr
        intro x hx
        rw [bne_iff_ne]
        intro hz
        apply hm q List.mem_cons_self x hx
        rw [Nat.add_mod, ← a088647h4c_mod_prod m M q, ← Nat.add_mod]
        exact hz

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def a088647h4c_firstOf (lo M a : ℕ) := lo+(a+M-lo%M)%M

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem a088647h4c_firstOf_congr {lo M m : ℕ} (hM : 0 < M) (hlo : lo ≤ m) :
    a088647h4c_firstOf lo M (m%M) = lo+(m-lo)%M := by
  unfold a088647h4c_firstOf
  congr 1
  have hd : m%M+M-lo%M+lo%M = m%M+M := Nat.sub_add_cancel (by have := Nat.mod_lt lo hM; omega)
  have he : (m-lo)%M+lo%M = m%M + ((m-lo)%M+lo%M)/M*M := by
    have z := Nat.mod_add_div ((m-lo)%M+lo%M) M
    have hm : (m-lo+lo)%M = m%M := by rw [Nat.sub_add_cancel hlo]
    rw [Nat.add_mod] at hm
    rw [hm, mul_comm M] at z
    exact z.symm
  have hf : (m%M+M-lo%M)+((m-lo)%M+lo%M)/M*M = (m-lo)%M+M := by omega
  have hmod := congrArg (· % M) hf
  simpa only [Nat.add_mul_mod_self_right, Nat.add_mod_right, Nat.mod_mod] using hmod

set_option maxHeartbeats 0 in

/-- Some concatenation has a factor q with 1 < q, and either q * q is at most the
concatenation or q divides the fixed modulus P. -/
def a088647h4c_Good (b P : ℕ) (xs : List ℕ) (m : ℕ) : Prop :=
  ∃ x ∈ xs, ∃ q, 1 < q ∧ (q*q ≤ x*b+m ∨ q ∣ P) ∧ (x*b+m)%q = 0

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem a088647h4c_sieve_sound {b P M first t w q inv : ℕ} {xs : List ℕ}
    (hxs : ∀ x ∈ xs, 0 < x) (hq : 1 < q) (hqq : q*q ≤ b)
    (hinv : M*inv%q=1) (ht : t < w)
    (hb : ((a088647h4c_extend w q (a088647h4c_block b q inv xs)) >>> (first*inv%q)).testBit t = false) :
    a088647h4c_Good b P xs (first+M*t) := by
  rw [a088647h4c_repeat_bit hq.pos (a088647h4c_block_lt hq.pos b inv xs) ht (Nat.mod_lt _ hq.pos)] at hb
  have hi := Nat.mod_lt (first*inv%q+t) hq.pos
  rw [a088647h4c_block,Nat.testBit_xor,a088647h4c_ones_bit,decide_eq_true hi] at hb
  have hbit : (a088647h4c_bitMask (a088647h4c_ix b q inv) xs).testBit ((first*inv%q+t)%q) = true := by
    cases h : (a088647h4c_bitMask (a088647h4c_ix b q inv) xs).testBit ((first*inv%q+t)%q) <;> simp_all
  obtain ⟨x,hx,he⟩ := (a088647h4c_bitMask_bit _ _ _).mp hbit
  have hle : b ≤ x*b := by simpa using Nat.mul_le_mul_right b (hxs x hx)
  exact ⟨x,hx,q,hq,Or.inl (by omega),a088647h4c_residue_eq hq.pos hinv he⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def a088647h4c_ruleOK (b M : ℕ) (r : ℕ × ℕ) : Bool :=
  decide (1 < r.1 ∧ r.1*r.1 ≤ b ∧ M*r.2%r.1=1)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def a088647h4c_masks (b w : ℕ) (xs : List ℕ) (rs : List (ℕ × ℕ)) : List (ℕ × ℕ × ℕ) :=
  rs.map fun r => (r.1,r.2,a088647h4c_extend w r.1 (a088647h4c_block b r.1 r.2 xs))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def a088647h4c_maskStep (first v : ℕ) (rule : ℕ × ℕ × ℕ) : ℕ :=
  v &&& (rule.2.2 >>> (first*rule.2.1%rule.1))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem a088647h4c_fold_sound {b P M first t w : ℕ} {xs : List ℕ}
    (hxs : ∀ x ∈ xs, 0 < x) (ht : t < w)
    {rs : List (ℕ × ℕ)} (hr : rs.all (a088647h4c_ruleOK b M) = true)
    {v : ℕ} (hstart : v.testBit t = true)
    (hz : ((a088647h4c_masks b w xs rs).foldl (a088647h4c_maskStep first) v).testBit t = false) :
    a088647h4c_Good b P xs (first+M*t) := by
  induction rs generalizing v with
  | nil => simp [a088647h4c_masks,hstart] at hz
  | cons r rs ih =>
    obtain ⟨q,inv⟩ := r
    simp only [List.all_cons,Bool.and_eq_true,a088647h4c_ruleOK,decide_eq_true_eq] at hr
    obtain ⟨⟨hq,hqq,hinv⟩,hrest⟩ := hr
    cases hbit : ((a088647h4c_extend w q (a088647h4c_block b q inv xs)) >>> (first*inv%q)).testBit t with
    | false => exact a088647h4c_sieve_sound hxs hq hqq hinv ht hbit
    | true =>
      apply ih hrest (v := v &&& (a088647h4c_extend w q (a088647h4c_block b q inv xs) >>> (first*inv%q)))
      · simpa only [Nat.testBit_and,hstart,hbit,Bool.true_and]
      · simpa only [a088647h4c_masks,List.map_cons,List.foldl_cons,a088647h4c_maskStep] using hz

/-! Fast versions for kernel evaluation, written with raw primitives and recursors. -/

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
noncomputable def a088647h4c_fbm (b q inv : ℕ) (xs : List ℕ) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0
    (fun x _ ih => Nat.lor (Nat.pow 2 (Nat.mod (Nat.sub q (Nat.mod (Nat.mul (Nat.mul x b) inv) q)) q)) ih) xs

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem a088647h4c_fbm_eq (b q inv : ℕ) (xs : List ℕ) :
    a088647h4c_fbm b q inv xs = a088647h4c_bitMask (a088647h4c_ix b q inv) xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    show Nat.lor _ (a088647h4c_fbm b q inv xs) = _
    rw [ih]; rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
noncomputable def a088647h4c_fmasks (b w : ℕ) (xs : List ℕ) (rs : List (ℕ × ℕ)) : List (ℕ × ℕ × ℕ) :=
  List.rec (motive := fun _ => List (ℕ × ℕ × ℕ)) []
    (fun r _ ih => (r.1, r.2, Nat.mul (Nat.xor (Nat.sub (Nat.pow 2 r.1) 1) (a088647h4c_fbm b r.1 r.2 xs))
      (Nat.div (Nat.sub (Nat.pow 2 (Nat.mul r.1 (Nat.div (Nat.sub (Nat.add w (Nat.mul 2 r.1)) 2) r.1))) 1)
        (Nat.sub (Nat.pow 2 r.1) 1))) :: ih) rs

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem a088647h4c_fmasks_eq (b w : ℕ) (xs : List ℕ) (rs : List (ℕ × ℕ)) :
    a088647h4c_fmasks b w xs rs = a088647h4c_masks b w xs rs := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    show _ :: a088647h4c_fmasks b w xs rs = _
    rw [ih]
    simp only [a088647h4c_masks, List.map_cons, List.cons.injEq, and_true]
    rw [a088647h4c_extend, a088647h4c_block, ← a088647h4c_fbm_eq]
    rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
noncomputable def a088647h4c_fsv (f : ℕ) (ms : List (ℕ × ℕ × ℕ)) : ℕ → ℕ :=
  List.rec (motive := fun _ => ℕ → ℕ) (fun v => v)
    (fun r _ ih v => ih (Nat.land v (Nat.shiftRight r.2.2 (Nat.mod (Nat.mul f r.2.1) r.1)))) ms

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem a088647h4c_fsv_eq (f : ℕ) (ms : List (ℕ × ℕ × ℕ)) (v : ℕ) :
    a088647h4c_fsv f ms v = ms.foldl (a088647h4c_maskStep f) v := by
  induction ms generalizing v with
  | nil => rfl
  | cons r rs ih => exact ih _

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
noncomputable def a088647h4c_gcdOK (b P : ℕ) (xs : List ℕ) (m : ℕ) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun x _ ih => Nat.blt 1 (Nat.gcd (Nat.add (Nat.mul x b) m) P) || ih) xs

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem a088647h4c_gcdOK_sound {b P : ℕ} {xs : List ℕ} {m : ℕ} (h : a088647h4c_gcdOK b P xs m = true) :
    a088647h4c_Good b P xs m := by
  induction xs with
  | nil => change false = true at h; cases h
  | cons x xs ih =>
    change (Nat.blt 1 (Nat.gcd (x*b+m) P) || a088647h4c_gcdOK b P xs m) = true at h
    rw [Bool.or_eq_true] at h
    rcases h with h | h
    · have h1 : 1 < Nat.gcd (x*b+m) P := Nat.le_of_ble_eq_true h
      exact ⟨x, List.mem_cons_self, _, h1, Or.inr (Nat.gcd_dvd_right _ _),
        Nat.mod_eq_zero_of_dvd (Nat.gcd_dvd_left _ _)⟩
    · obtain ⟨y, hy, q, h1, h2, h3⟩ := ih h
      exact ⟨y, List.mem_cons_of_mem _ hy, q, h1, h2, h3⟩

/-- Every position of every listed row is good. -/
def a088647h4c_RowsGood (b P M hi : ℕ) (xs : List ℕ) (fs : List ℕ) : Prop :=
  ∀ f ∈ fs, ∀ t, t < (hi-f)/M+1 → a088647h4c_Good b P xs (f+M*t)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem a088647h4c_rowsGood_append {b P M hi : ℕ} {xs fs gs : List ℕ}
    (h1 : a088647h4c_RowsGood b P M hi xs fs) (h2 : a088647h4c_RowsGood b P M hi xs gs) :
    a088647h4c_RowsGood b P M hi xs (fs ++ gs) := by
  intro f hf
  rcases List.mem_append.mp hf with hf | hf
  · exact h1 f hf
  · exact h2 f hf

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def a088647h4c_wheelOK (b : ℕ) (ps : List ℕ) : Bool := ps.all fun q => decide (1 < q ∧ q*q ≤ b)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def a088647h4c_cover (b M lo hi : ℕ) (xs ps : List ℕ) : List ℕ :=
  ((a088647h4c_wheel ps b xs 1 [0]).2.map (a088647h4c_firstOf lo M)).filter (fun f => decide (f ≤ hi))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem a088647h4c_cover_sound {b P M lo hi : ℕ} {xs ps fs : List ℕ}
    (hM : 0 < M) (he : (a088647h4c_wheel ps b xs 1 [0]).1 = M)
    (hxs : ∀ x ∈ xs, 0 < x) (hps : a088647h4c_wheelOK b ps = true)
    (hc : a088647h4c_cover b M lo hi xs ps = fs)
    (hs : a088647h4c_RowsGood b P M hi xs fs) (m : ℕ) (hl : lo ≤ m) (hh : m ≤ hi) :
    a088647h4c_Good b P xs m := by
  by_contra hn
  have hp (q : ℕ) (hq : q ∈ ps) : 1 < q ∧ q*q ≤ b := by
    exact of_decide_eq_true (List.all_eq_true.mp hps q hq)
  have hmod (q : ℕ) (hq : q ∈ ps) (x : ℕ) (hx : x ∈ xs) : (x*b+m)%q ≠ 0 := by
    intro hz
    have hle : b ≤ x*b := by simpa using Nat.mul_le_mul_right b (hxs x hx)
    exact hn ⟨x, hx, q, (hp q hq).1, Or.inl (by have := (hp q hq).2; omega), hz⟩
  have hw := a088647h4c_wheel_mem ps b m 1 xs [0] (fun q hq => (hp q hq).1.pos) hmod (by simp [Nat.mod_one])
  rw [he] at hw
  have hfirst := a088647h4c_firstOf_congr hM hl
  have hmd := Nat.mod_add_div (m-lo) M
  have hle : a088647h4c_firstOf lo M (m%M) ≤ m := by rw [hfirst]; omega
  have hmem : a088647h4c_firstOf lo M (m%M) ∈ fs := by
    rw [← hc, a088647h4c_cover]
    exact List.mem_filter.mpr ⟨List.mem_map.mpr ⟨m%M,hw,rfl⟩,decide_eq_true (hle.trans hh)⟩
  have hrepr : m = a088647h4c_firstOf lo M (m%M) + M*((m-lo)/M) := by
    rw [hfirst]; omega
  apply hn
  rw [hrepr]
  apply hs _ hmem
  have h1 : M*((m-lo)/M) ≤ hi - a088647h4c_firstOf lo M (m%M) := by omega
  have h2 : (m-lo)/M ≤ (hi - a088647h4c_firstOf lo M (m%M))/M :=
    (Nat.le_div_iff_mul_le hM).mpr (by rw [Nat.mul_comm]; exact h1)
  omega

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
noncomputable def a088647h4c_prod (l : List ℕ) : ℕ :=
  List.rec (motive := fun _ => ℕ) 1 (fun a _ ih => Nat.mul a ih) l

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem a088647h4c_prod_small (l : List ℕ) (hl : ∀ a ∈ l, 0 < a ∧ a ≤ 100000) (p : ℕ) (hp : p.Prime)
    (hd : p ∣ a088647h4c_prod l) : p ≤ 100000 := by
  induction l with
  | nil => exact absurd (Nat.eq_one_of_dvd_one hd) hp.ne_one
  | cons a l ih =>
    change p ∣ a * a088647h4c_prod l at hd
    rcases (Nat.Prime.dvd_mul hp).mp hd with h | h
    · have ha := hl a List.mem_cons_self
      exact le_trans (Nat.le_of_dvd ha.1 h) ha.2
    · exact ih (fun b hb => hl b (List.mem_cons_of_mem _ hb)) h



/-! Bit-tree walk over a survivor bitset: every set bit gets the predicate `good`. -/

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
noncomputable def a088647h4c_lv (n : ℕ) : List (ℕ × ℕ) :=
  Nat.rec (motive := fun _ => List (ℕ × ℕ)) []
    (fun k ih => (Nat.pow 2 k, Nat.sub (Nat.pow 2 (Nat.pow 2 k)) 1) :: ih) n

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
noncomputable def a088647h4c_chk (good : ℕ → Bool) (L : List (ℕ × ℕ)) : ℕ → ℕ → Bool :=
  List.rec (motive := fun _ => ℕ → ℕ → Bool)
    (fun t0 z => Nat.beq z 0 || (Nat.beq z 1 && good t0))
    (fun hm _ ih t0 z => Nat.beq z 0 ||
      (ih t0 (Nat.land z hm.2) && ih (Nat.add t0 hm.1) (Nat.shiftRight z hm.1))) L

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem a088647h4c_chk_sound (good : ℕ → Bool) (n : ℕ) : ∀ (t0 z t : ℕ),
    a088647h4c_chk good (a088647h4c_lv n) t0 z = true → z.testBit t = true → good (t0 + t) = true := by
  induction n with
  | zero =>
    intro t0 z t h hz
    change (Nat.beq z 0 || (Nat.beq z 1 && good t0)) = true at h
    rw [Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with h | ⟨h1, hg⟩
    · have h0 : z = 0 := Nat.eq_of_beq_eq_true h
      subst h0; simp at hz
    · have h0 : z = 1 := Nat.eq_of_beq_eq_true h1
      subst h0
      have ht : t = 0 := by
        rcases t with _ | t
        · rfl
        · simp [Nat.testBit_succ] at hz
      subst ht; simpa using hg
  | succ n ih =>
    intro t0 z t h hz
    change (Nat.beq z 0 || (a088647h4c_chk good (a088647h4c_lv n) t0 (Nat.land z (Nat.sub (Nat.pow 2 (Nat.pow 2 n)) 1)) &&
      a088647h4c_chk good (a088647h4c_lv n) (Nat.add t0 (Nat.pow 2 n)) (Nat.shiftRight z (Nat.pow 2 n)))) = true at h
    rw [Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with h | ⟨h1, h2⟩
    · have h0 : z = 0 := Nat.eq_of_beq_eq_true h
      subst h0; simp at hz
    · by_cases ht : t < 2^n
      · apply ih t0 _ t h1
        change (z &&& (2^(2^n)-1)).testBit t = true
        have hlt : t < 2^(2^n) := lt_trans ht Nat.lt_two_pow_self
        simp [Nat.testBit_and, hz, a088647h4c_ones_bit, hlt, ht]
      · have hb : (Nat.shiftRight z (Nat.pow 2 n)).testBit (t - 2^n) = true := by
          change (z >>> 2^n).testBit (t - 2^n) = true
          rw [Nat.testBit_shiftRight, show 2^n + (t - 2^n) = t by omega]
          exact hz
        have := ih (Nat.add t0 (Nat.pow 2 n)) _ (t - 2^n) h2 hb
        have he : Nat.add t0 (Nat.pow 2 n) + (t - 2^n) = t0 + t := by
          change t0 + 2^n + (t - 2^n) = t0 + t
          omega
        rwa [he] at this

/-! Explicit factor certificates for the few survivors with no prime factor below 10^5. -/

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
noncomputable def a088647h4c_wit (b q m : ℕ) (xs : List ℕ) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun x _ ih => (Nat.blt 1 q && Nat.ble (Nat.mul q q) (Nat.add (Nat.mul x b) m) &&
      Nat.beq (Nat.mod (Nat.add (Nat.mul x b) m) q) 0) || ih) xs

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem a088647h4c_wit_sound {b P q m : ℕ} {xs : List ℕ} (h : a088647h4c_wit b q m xs = true) :
    a088647h4c_Good b P xs m := by
  induction xs with
  | nil => change false = true at h; cases h
  | cons x xs ih =>
    change ((Nat.blt 1 q && Nat.ble (q*q) (x*b+m) && Nat.beq ((x*b+m)%q) 0) ||
      a088647h4c_wit b q m xs) = true at h
    rw [Bool.or_eq_true, Bool.and_eq_true, Bool.and_eq_true] at h
    rcases h with ⟨⟨h1, h2⟩, h3⟩ | h
    · exact ⟨x, List.mem_cons_self, q, Nat.le_of_ble_eq_true h1, Or.inl (Nat.le_of_ble_eq_true h2),
        Nat.eq_of_beq_eq_true h3⟩
    · obtain ⟨y, hy, r, h1, h2, h3⟩ := ih h
      exact ⟨y, List.mem_cons_of_mem _ hy, r, h1, h2, h3⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
noncomputable def a088647h4c_hardOK (b m : ℕ) (xs : List ℕ) (H : List (ℕ × ℕ)) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun e _ ih => (Nat.beq m e.1 && a088647h4c_wit b e.2 m xs) || ih) H

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem a088647h4c_hardOK_sound {b P m : ℕ} {xs : List ℕ} {H : List (ℕ × ℕ)}
    (h : a088647h4c_hardOK b m xs H = true) : a088647h4c_Good b P xs m := by
  induction H with
  | nil => change false = true at h; cases h
  | cons e H ih =>
    change ((Nat.beq m e.1 && a088647h4c_wit b e.2 m xs) || a088647h4c_hardOK b m xs H) = true at h
    rw [Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with ⟨_, h2⟩ | h
    · exact a088647h4c_wit_sound h2
    · exact ih h

/-! Residues where some concatenation is divisible by 23. -/

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
noncomputable def a088647h4c_hit (b z : ℕ) (xs : List ℕ) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun x _ ih => Nat.beq (Nat.mod (Nat.add (Nat.mul x b) z) 23) 0 || ih) xs

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem a088647h4c_hit_sound {b P z M19 k : ℕ} {xs : List ℕ} (hxs : ∀ x ∈ xs, 0 < x) (hb : 529 ≤ b)
    (h : a088647h4c_hit b z xs = true) : a088647h4c_Good b P xs (z + (M19*23)*k) := by
  induction xs with
  | nil => change false = true at h; cases h
  | cons x xs ih =>
    change (Nat.beq ((x*b+z)%23) 0 || a088647h4c_hit b z xs) = true at h
    rw [Bool.or_eq_true] at h
    rcases h with h | h
    · have h0 : (x*b+z)%23 = 0 := Nat.eq_of_beq_eq_true h
      have hle : b ≤ x*b := by simpa using Nat.mul_le_mul_right b (hxs x List.mem_cons_self)
      refine ⟨x, List.mem_cons_self, 23, by norm_num, Or.inl (by omega), ?_⟩
      rw [show x*b+(z+(M19*23)*k) = (x*b+z) + 23*(M19*k) by ring, Nat.add_mul_mod_self_left, h0]
    · obtain ⟨y, hy, r, h1, h2, h3⟩ := ih (fun a ha => hxs a (List.mem_cons_of_mem _ ha)) h
      exact ⟨y, List.mem_cons_of_mem _ hy, r, h1, h2, h3⟩

/-! One sub-row: positions g + M*s, sieved by the masks, then gcd or certificate per survivor. -/

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
noncomputable def a088647h4c_subOK (b P M hi w : ℕ) (xs : List ℕ) (ms : List (ℕ × ℕ × ℕ))
    (H : List (ℕ × ℕ)) (g : ℕ) : Bool :=
  Nat.ble (Nat.add (Nat.div (Nat.sub hi g) M) 1) w &&
    a088647h4c_chk (fun s => a088647h4c_gcdOK b P xs (Nat.add g (Nat.mul M s)) ||
        a088647h4c_hardOK b (Nat.add g (Nat.mul M s)) xs H)
      (a088647h4c_lv 18) 0 (a088647h4c_fsv g ms (Nat.sub (Nat.pow 2 (Nat.add (Nat.div (Nat.sub hi g) M) 1)) 1))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem a088647h4c_subOK_sound {b P M hi w : ℕ} {xs : List ℕ} {rs : List (ℕ × ℕ)} {H : List (ℕ × ℕ)} {g : ℕ}
    (hxs : ∀ x ∈ xs, 0 < x) (hr : rs.all (a088647h4c_ruleOK b M) = true)
    (h : a088647h4c_subOK b P M hi w xs (a088647h4c_fmasks b w xs rs) H g = true) :
    ∀ s, s < (hi-g)/M+1 → a088647h4c_Good b P xs (g+M*s) := by
  change (Nat.ble ((hi-g)/M+1) w && a088647h4c_chk _ (a088647h4c_lv 18) 0
    (a088647h4c_fsv g (a088647h4c_fmasks b w xs rs) (2^((hi-g)/M+1)-1))) = true at h
  rw [Bool.and_eq_true] at h
  obtain ⟨hw, hc⟩ := h
  have hw' : (hi-g)/M+1 ≤ w := Nat.le_of_ble_eq_true hw
  rw [a088647h4c_fmasks_eq, a088647h4c_fsv_eq] at hc
  intro s hs
  cases hbit : ((a088647h4c_masks b w xs rs).foldl (a088647h4c_maskStep g) (2^((hi-g)/M+1)-1)).testBit s with
  | false =>
    exact a088647h4c_fold_sound hxs (by omega) hr (by simp [a088647h4c_ones_bit, hs]) hbit
  | true =>
    have hg := a088647h4c_chk_sound _ 18 0 _ s hc hbit
    rw [Nat.zero_add, Bool.or_eq_true] at hg
    rcases hg with hg | hg
    · exact a088647h4c_gcdOK_sound hg
    · exact a088647h4c_hardOK_sound hg

/-! One row of the wheel modulo M19, split into 23 sub-rows modulo M = 23 * M19. -/

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
noncomputable def a088647h4c_allRec (p : ℕ → Bool) (l : List ℕ) : Bool :=
  List.rec (motive := fun _ => Bool) true (fun j _ ih => p j && ih) l

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem a088647h4c_allRec_mem {p : ℕ → Bool} {l : List ℕ} (h : a088647h4c_allRec p l = true) :
    ∀ j ∈ l, p j = true := by
  induction l with
  | nil => intro j hj; cases hj
  | cons a l ih =>
    change (p a && a088647h4c_allRec p l) = true at h
    rw [Bool.and_eq_true] at h
    intro j hj
    rcases List.mem_cons.mp hj with rfl | hj
    · exact h.1
    · exact ih h.2 j hj

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
noncomputable def a088647h4c_rowOK (b P M19 M hi w : ℕ) (xs : List ℕ) (ms : List (ℕ × ℕ × ℕ))
    (row : ℕ × List (ℕ × ℕ)) : Bool :=
  a088647h4c_allRec (fun j => a088647h4c_hit b (Nat.add row.1 (Nat.mul M19 j)) xs ||
    a088647h4c_subOK b P M hi w xs ms row.2 (Nat.add row.1 (Nat.mul M19 j))) (List.range 23)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem a088647h4c_rowOK_sound {b P M19 M hi w : ℕ} {xs : List ℕ} {rs : List (ℕ × ℕ)}
    (hxs : ∀ x ∈ xs, 0 < x) (hb : 529 ≤ b) (hM : M = M19*23) (hM19 : 0 < M19)
    (hr : rs.all (a088647h4c_ruleOK b M) = true) (row : ℕ × List (ℕ × ℕ))
    (h : a088647h4c_rowOK b P M19 M hi w xs (a088647h4c_fmasks b w xs rs) row = true) :
    ∀ t, t < (hi-row.1)/M19+1 → a088647h4c_Good b P xs (row.1+M19*t) := by
  intro t ht
  have hj := a088647h4c_allRec_mem h (t%23) (List.mem_range.mpr (Nat.mod_lt _ (by norm_num)))
  rw [Bool.or_eq_true] at hj
  have hsplit : row.1+M19*t = (row.1+M19*(t%23)) + M*(t/23) := by
    have := Nat.mod_add_div t 23
    rw [hM]
    calc row.1+M19*t = row.1+M19*(t%23+23*(t/23)) := by rw [this]
      _ = _ := by ring
  rw [hsplit]
  rcases hj with hj | hj
  · rw [hM]; exact a088647h4c_hit_sound hxs hb hj
  · apply a088647h4c_subOK_sound hxs hr hj
    have h1 : t ≤ (hi-row.1)/M19 := by omega
    have h2 : M19*t ≤ hi-row.1 := by
      have := (Nat.le_div_iff_mul_le hM19).mp h1
      rw [Nat.mul_comm]; exact this
    have h3 : M19*t = M19*(t%23) + M*(t/23) := by
      have := Nat.mod_add_div t 23
      rw [hM]
      calc M19*t = M19*(t%23+23*(t/23)) := by rw [this]
        _ = _ := by ring
    have hMpos : 0 < M := by rw [hM]; omega
    have h4 : M*(t/23) ≤ hi - (row.1+M19*(t%23)) := by omega
    have h5 : t/23 ≤ (hi - (row.1+M19*(t%23)))/M :=
      (Nat.le_div_iff_mul_le hMpos).mpr (by rw [Nat.mul_comm]; exact h4)
    show t/23 < (hi - (row.1+M19*(t%23)))/M+1
    omega

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem a088647h4c_rows_sound {b P M19 M hi w : ℕ} {xs : List ℕ} {rs : List (ℕ × ℕ)}
    (hxs : ∀ x ∈ xs, 0 < x) (hb : 529 ≤ b) (hM : M = M19*23) (hM19 : 0 < M19)
    (hr : rs.all (a088647h4c_ruleOK b M) = true) (rows : List (ℕ × List (ℕ × ℕ)))
    (h : rows.all (a088647h4c_rowOK b P M19 M hi w xs (a088647h4c_fmasks b w xs rs)) = true) :
    a088647h4c_RowsGood b P M19 hi xs (rows.map Prod.fst) := by
  intro f hf t ht
  obtain ⟨row, hrow, rfl⟩ := List.mem_map.mp hf
  exact a088647h4c_rowOK_sound hxs hb hM hM19 hr row (List.all_eq_true.mp h row hrow) t ht

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_xs : List ℕ := [1, 3, 7, 73, 433, 607, 13381, 37279, 4800307, 1281054613, 63338216281, 510720654589]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_rs : List (ℕ × ℕ) := [(29,12),(31,26),(37,1),(41,2),(43,18),(47,26),(53,30),(59,12),(61,55),(67,64),(71,61),(73,66),(79,29),(83,31),(89,76),(97,95),(101,64),(103,67),(107,75),(109,45),(113,70),(127,35),(131,1),(137,64),(139,105),(149,12),(151,40),(157,121),(163,128),(167,49),(173,68),(179,17),(181,41),(191,189),(193,33),(197,60),(199,63),(211,50),(223,129),(227,189),(229,58),(233,101),(239,34),(241,9),(251,172),(257,81),(263,168),(269,145),(271,129),(277,161),(281,235),(283,177),(293,222),(307,244),(311,189),(313,216),(317,316),(331,302),(337,320),(347,181),(349,142),(353,338),(359,28),(367,269),(373,110),(379,159),(383,214),(389,23),(397,339),(401,143),(409,256),(419,198),(421,77),(431,310),(433,397),(439,425),(443,300),(449,237),(457,141),(461,129),(463,328),(467,40),(479,437),(487,227),(491,37),(499,489),(503,238),(509,467),(521,7),(523,282),(541,262),(547,508),(557,184),(563,368),(569,288),(571,542),(577,311),(587,293),(593,75),(599,476),(601,122),(607,342),(613,607),(617,435),(619,255),(631,275),(641,159),(643,258),(647,499),(653,145),(659,437),(661,395),(673,424),(677,426),(683,333),(691,202),(701,297),(709,218),(719,520),(727,127),(733,686),(739,581),(743,592),(751,611),(757,260),(761,548),(769,469),(773,34),(787,126),(797,670),(809,593),(811,629),(821,32),(823,63),(827,574),(829,306),(839,388),(853,588),(857,715),(859,200),(863,813),(877,810),(881,128),(883,391),(887,425),(907,77),(911,660),(919,893),(929,202),(937,733),(941,126),(947,295),(953,165),(967,236),(971,938),(977,491),(983,186),(991,907),(997,917),(1009,177),(1013,650),(1019,962),(1021,689),(1031,571),(1033,129),(1039,480),(1049,633),(1051,997),(1061,631),(1063,354),(1069,948),(1087,550),(1091,704),(1093,415),(1097,784),(1103,527),(1109,302),(1117,422),(1123,193),(1129,229),(1151,913),(1153,1066),(1163,53),(1171,6),(1181,473),(1187,271),(1193,289),(1201,796),(1213,213),(1217,277),(1223,520),(1229,634),(1231,382),(1237,201),(1249,722),(1259,182),(1277,391),(1279,833),(1283,633),(1289,775),(1291,259),(1297,1086),(1301,813),(1303,199),(1307,700),(1319,269),(1321,823),(1327,528),(1361,297),(1367,369),(1373,986),(1381,572),(1399,153),(1409,934),(1423,1105),(1427,246),(1429,1308),(1433,841),(1439,1176),(1447,1352),(1451,850),(1453,711),(1459,134),(1471,1120),(1481,933),(1483,353),(1487,1199),(1489,1269),(1493,575),(1499,1226),(1511,1018),(1523,880),(1531,1349),(1543,797),(1549,734),(1553,1540),(1559,1507),(1567,993),(1571,1237),(1579,367),(1583,1008),(1597,1526),(1601,1285),(1607,1177),(1609,792),(1613,997),(1619,510),(1621,212),(1627,823),(1637,1622),(1657,376),(1663,1444),(1667,137),(1669,756),(1693,1445),(1697,555),(1699,1602),(1709,171),(1721,196),(1723,673),(1733,1010),(1741,738),(1747,697),(1753,732),(1759,702),(1777,666),(1783,1415),(1787,1696),(1789,1578),(1801,1080),(1811,1172),(1823,1232),(1831,970),(1847,709),(1861,1290),(1867,1451),(1871,1115),(1873,199),(1877,297),(1879,1219),(1889,653),(1901,560),(1907,930),(1913,1233),(1931,1039),(1933,1116),(1949,653),(1951,25),(1973,1700),(1979,1791),(1987,282),(1993,32),(1997,1165),(1999,72)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_gs : List ℕ := [2003,2011,2017,2027,2029,2039,2053,2063,2069,2081,2083,2087,2089,2099,2111,2113,2129,2131,2137,2141,2143,2153,2161,2179,2203,2207,2213,2221,2237,2239,2243,2251,2267,2269,2273,2281,2287,2293,2297,2309,2311,2333,2339,2341,2347,2351,2357,2371,2377,2381,2383,2389,2393,2399,2411,2417,2423,2437,2441,2447,2459,2467,2473,2477,2503,2521,2531,2539,2543,2549,2551,2557,2579,2591,2593,2609,2617,2621,2633,2647,2657,2659,2663,2671,2677,2683,2687,2689,2693,2699,2707,2711,2713,2719,2729,2731,2741,2749,2753,2767,2777,2789,2791,2797,2801,2803,2819,2833,2837,2843,2851,2857,2861,2879,2887,2897,2903,2909,2917,2927,2939,2953,2957,2963,2969,2971,2999,3001,3011,3019,3023,3037,3041,3049,3061,3067,3079,3083,3089,3109,3119,3121,3137,3163,3167,3169,3181,3187,3191,3203,3209,3217,3221,3229,3251,3253,3257,3259,3271,3299,3301,3307,3313,3319,3323,3329,3331,3343,3347,3359,3361,3371,3373,3389,3391,3407,3413,3433,3449,3457,3461,3463,3467,3469,3491,3499,3511,3517,3527,3529,3533,3539,3541,3547,3557,3559,3571,3581,3583,3593,3607,3613,3617,3623,3631,3637,3643,3659,3671,3673,3677,3691,3697,3701,3709,3719,3727,3733,3739,3761,3767,3769,3779,3793,3797,3803,3821,3823,3833,3847,3851,3853,3863,3877,3881,3889,3907,3911,3917,3919,3923,3929,3931,3943,3947,3967,3989,4001,4003,4007,4013,4019,4021,4027,4049,4051,4057,4073,4079,4091,4093,4099,4111,4127,4129,4133,4139,4153,4157,4159,4177,4201,4211,4217,4219,4229,4231,4241,4243,4253,4259,4261,4271,4273,4283,4289,4297,4327,4337,4339,4349,4357,4363,4373,4391,4397,4409,4421,4423,4441,4447,4451,4457,4463,4481,4483,4493,4507,4513,4517,4519,4523,4547,4549,4561,4567,4583,4591,4597,4603,4621,4637,4639,4643,4649,4651,4657,4663,4673,4679,4691,4703,4721,4723,4729,4733,4751,4759,4783,4787,4789,4793,4799,4801,4813,4817,4831,4861,4871,4877,4889,4903,4909,4919,4931,4933,4937,4943,4951,4957,4967,4969,4973,4987,4993,4999,5003,5009,5011,5021,5023,5039,5051,5059,5077,5081,5087,5099,5101,5107,5113,5119,5147,5153,5167,5171,5179,5189,5197,5209,5227,5231,5233,5237,5261,5273,5279,5281,5297,5303,5309,5323,5333,5347,5351,5381,5387,5393,5399,5407,5413,5417,5419,5431,5437,5441,5443,5449,5471,5477,5479,5483,5501,5503,5507,5519,5521,5527,5531,5557,5563,5569,5573,5581,5591,5623,5639,5641,5647,5651,5653,5657,5659,5669,5683,5689,5693,5701,5711,5717,5737,5741,5743,5749,5779,5783,5791,5801,5807,5813,5821,5827,5839,5843,5849,5851,5857,5861,5867,5869,5879,5881,5897,5903,5923,5927,5939,5953,5981,5987,6007,6011,6029,6037,6043,6047,6053,6067,6073,6079,6089,6091,6101,6113,6121,6131,6133,6143,6151,6163,6173,6197,6199,6203,6211,6217,6221,6229,6247,6257,6263,6269,6271,6277,6287,6299,6301,6311,6317,6323,6329,6337,6343,6353,6359,6361,6367,6373,6379,6389,6397,6421,6427,6449,6451,6469,6473,6481,6491,6521,6529,6547,6551,6553,6563,6569,6571,6577,6581,6599,6607,6619,6637,6653,6659,6661,6673,6679,6689,6691,6701,6703,6709,6719,6733,6737,6761,6763,6779,6781,6791,6793,6803,6823,6827,6829,6833,6841,6857,6863,6869,6871,6883,6899,6907,6911,6917,6947,6949,6959,6961,6967,6971,6977,6983,6991,6997,7001,7013,7019,7027,7039,7043,7057,7069,7079,7103,7109,7121,7127,7129,7151,7159,7177,7187,7193,7207,7211,7213,7219,7229,7237,7243,7247,7253,7283,7297,7307,7309,7321,7331,7333,7349,7351,7369,7393,7411,7417,7433,7451,7457,7459,7477,7481,7487,7489,7499,7507,7517,7523,7529,7537,7541,7547,7549,7559,7561,7573,7577,7583,7589,7591,7603,7607,7621,7639,7643,7649,7669,7673,7681,7687,7691,7699,7703,7717,7723,7727,7741,7753,7757,7759,7789,7793,7817,7823,7829,7841,7853,7867,7873,7877,7879,7883,7901,7907,7919,7927,7933,7937,7949,7951,7963,7993,8009,8011,8017,8039,8053,8059,8069,8081,8087,8089,8093,8101,8111,8117,8123,8147,8161,8167,8171,8179,8191,8209,8219,8221,8231,8233,8237,8243,8263,8269,8273,8287,8291,8293,8297,8311,8317,8329,8353,8363,8369,8377,8387,8389,8419,8423,8429,8431,8443,8447,8461,8467,8501,8513,8521,8527,8537,8539,8543,8563,8573,8581,8597,8599,8609,8623,8627,8629,8641,8647,8663,8669,8677,8681,8689,8693,8699,8707,8713,8719,8731,8737,8741,8747,8753,8761,8779,8783,8803,8807,8819,8821,8831,8837,8839,8849,8861,8863,8867,8887,8893,8923,8929,8933,8941,8951,8963,8969,8971,8999,9001,9007,9011,9013,9029,9041,9043,9049,9059,9067,9091,9103,9109,9127,9133,9137,9151,9157,9161,9173,9181,9187,9199,9203,9209,9221,9227,9239,9241,9257,9277,9281,9283,9293,9311,9319,9323,9337,9341,9343,9349,9371,9377,9391,9397,9403,9413,9419,9421,9431,9433,9437,9439,9461,9463,9467,9473,9479,9491,9497,9511,9521,9533,9539,9547,9551,9587,9601,9613,9619,9623,9629,9631,9643,9649,9661,9677,9679,9689,9697,9719,9721,9733,9739,9743,9749,9767,9769,9781,9787,9791,9803,9811,9817,9829,9833,9839,9851,9857,9859,9871,9883,9887,9901,9907,9923,9929,9931,9941,9949,9967,9973,10007,10009,10037,10039,10061,10067,10069,10079,10091,10093,10099,10103,10111,10133,10139,10141,10151,10159,10163,10169,10177,10181,10193,10211,10223,10243,10247,10253,10259,10267,10271,10273,10289,10301,10303,10313,10321,10331,10333,10337,10343,10357,10369,10391,10399,10427,10429,10433,10453,10457,10459,10463,10477,10487,10499,10501,10513,10529,10531,10559,10567,10589,10597,10601,10607,10613,10627,10631,10639,10651,10657,10663,10667,10687,10691,10709,10711,10723,10729,10733,10739,10753,10771,10781,10789,10799,10831,10837,10847,10853,10859,10861,10867,10883,10889,10891,10903,10909,10937,10939,10949,10957,10973,10979,10987,10993,11003,11027,11047,11057,11059,11069,11071,11083,11087,11093,11113,11117,11119,11131,11149,11159,11161,11171,11173,11177,11197,11213,11239,11243,11251,11257,11261,11273,11279,11287,11299,11311,11317,11321,11329,11351,11353,11369,11383,11393,11399,11411,11423,11437,11443,11447,11467,11471,11483,11489,11491,11497,11503,11519,11527,11549,11551,11579,11587,11593,11597,11617,11621,11633,11657,11677,11681,11689,11699,11701,11717,11719,11731,11743,11777,11779,11783,11789,11801,11807,11813,11821,11827,11831,11833,11839,11863,11867,11887,11897,11903,11909,11923,11927,11933,11939,11941,11953,11959,11969,11971,11981,11987,12007,12011,12037,12041,12043,12049,12071,12073,12097,12101,12107,12109,12113,12119,12143,12149,12157,12161,12163,12197,12203,12211,12227,12239,12241,12251,12253,12263,12269,12277,12281,12289,12301,12323,12329,12343,12347,12373,12377,12379,12391,12401,12409,12413,12421,12433,12437,12451,12457,12473,12479,12487,12491,12497,12503,12511,12517,12527,12539,12541,12547,12553,12569,12577,12583,12589,12601,12611,12613,12619,12637,12641,12647,12653,12659,12671,12689,12697,12703,12713,12721,12739,12743,12757,12763,12781,12791,12799,12809,12821,12823,12829,12841,12853,12889,12893,12899,12907,12911,12917,12919,12923,12941,12953,12959,12967,12973,12979,12983,13001,13003,13007,13009,13033,13037,13043,13049,13063,13093,13099,13103,13109,13121,13127,13147,13151,13159,13163,13171,13177,13183,13187,13217,13219,13229,13241,13249,13259,13267,13291,13297,13309,13313,13327,13331,13337,13339,13367,13381,13397,13399,13411,13417,13421,13441,13451,13457,13463,13469,13477,13487,13499,13513,13523,13537,13553,13567,13577,13591,13597,13613,13619,13627,13633,13649,13669,13679,13681,13687,13691,13693,13697,13709,13711,13721,13723,13729,13751,13757,13759,13763,13781,13789,13799,13807,13829,13831,13841,13859,13873,13877,13879,13883,13901,13903,13907,13913,13921,13931,13933,13963,13967,13997,13999,14009,14011,14029,14033,14051,14057,14071,14081,14083,14087,14107,14143,14149,14153,14159,14173,14177,14197,14207,14221,14243,14249,14251,14281,14293,14303,14321,14323,14327,14341,14347,14369,14387,14389,14401,14407,14411,14419,14423,14431,14437,14447,14449,14461,14479,14489,14503,14519,14533,14537,14543,14549,14551,14557,14561,14563,14591,14593,14621,14627,14629,14633,14639,14653,14657,14669,14683,14699,14713,14717,14723,14731,14737,14741,14747,14753,14759,14767,14771,14779,14783,14797,14813,14821,14827,14831,14843,14851,14867,14869,14879,14887,14891,14897,14923,14929,14939,14947,14951,14957,14969,14983,15013,15017,15031,15053,15061,15073,15077,15083,15091,15101,15107,15121,15131,15137,15139,15149,15161,15173,15187,15193,15199,15217,15227,15233,15241,15259,15263,15269,15271,15277,15287,15289,15299,15307,15313,15319,15329,15331,15349,15359,15361,15373,15377,15383,15391,15401,15413,15427,15439,15443,15451,15461,15467,15473,15493,15497,15511,15527,15541,15551,15559,15569,15581,15583,15601,15607,15619,15629,15641,15643,15647,15649,15661,15667,15671,15679,15683,15727,15731,15733,15737,15739,15749,15761,15767,15773,15787,15791,15797,15803,15809,15817,15823,15859,15877,15881,15887,15889,15901,15907,15913,15919,15923,15937,15959,15971,15973,15991,16001,16007,16033,16057,16061,16063,16067,16069,16073,16087,16091,16097,16103,16111,16127,16139,16141,16183,16187,16189,16193,16217,16223,16229,16231,16249,16253,16267,16273,16301,16319,16333,16339,16349,16361,16363,16369,16381,16411,16417,16421,16427,16433,16447,16451,16453,16477,16481,16487,16493,16519,16529,16547,16553,16561,16567,16573,16603,16607,16619,16631,16633,16649,16651,16657,16661,16673,16691,16693,16699,16703,16729,16741,16747,16759,16763,16787,16811,16823,16829,16831,16843,16871,16879,16883,16889,16901,16903,16921,16927,16931,16937,16943,16963,16979,16981,16987,16993,17011,17021,17027,17029,17033,17041,17047,17053,17077,17093,17099,17107,17117,17123,17137,17159,17167,17183,17189,17191,17203,17207,17209,17231,17239,17257,17291,17293,17299,17317,17321,17327,17333,17341,17351,17359,17377,17383,17387,17389,17393,17401,17417,17419,17431,17443,17449,17467,17471,17477,17483,17489,17491,17497,17509,17519,17539,17551,17569,17573,17579,17581,17597,17599,17609,17623,17627,17657,17659,17669,17681,17683,17707,17713,17729,17737,17747,17749,17761,17783,17789,17791,17807,17827,17837,17839,17851,17863,17881,17891,17903,17909,17911,17921,17923,17929,17939,17957,17959,17971,17977,17981,17987,17989,18013,18041,18043,18047,18049,18059,18061,18077,18089,18097,18119,18121,18127,18131,18133,18143,18149,18169,18181,18191,18199,18211,18217,18223,18229,18233,18251,18253,18257,18269,18287,18289,18301,18307,18311,18313,18329,18341,18353,18367,18371,18379,18397,18401,18413,18427,18433,18439,18443,18451,18457,18461,18481,18493,18503,18517,18521,18523,18539,18541,18553,18583,18587,18593,18617,18637,18661,18671,18679,18691,18701,18713,18719,18731,18743,18749,18757,18773,18787,18793,18797,18803,18839,18859,18869,18899,18911,18913,18917,18919,18947,18959,18973,18979,19001,19009,19013,19031,19037,19051,19069,19073,19079,19081,19087,19121,19139,19141,19157,19163,19181,19183,19207,19211,19213,19219,19231,19237,19249,19259,19267,19273,19289,19301,19309,19319,19333,19373,19379,19381,19387,19391,19403,19417,19421,19423,19427,19429,19433,19441,19447,19457,19463,19469,19471,19477,19483,19489,19501,19507,19531,19541,19543,19553,19559,19571,19577,19583,19597,19603,19609,19661,19681,19687,19697,19699,19709,19717,19727,19739,19751,19753,19759,19763,19777,19793,19801,19813,19819,19841,19843,19853,19861,19867,19889,19891,19913,19919,19927,19937,19949,19961,19963,19973,19979,19991,19993,19997,20011,20021,20023,20029,20047,20051,20063,20071,20089,20101,20107,20113,20117,20123,20129,20143,20147,20149,20161,20173,20177,20183,20201,20219,20231,20233,20249,20261,20269,20287,20297,20323,20327,20333,20341,20347,20353,20357,20359,20369,20389,20393,20399,20407,20411,20431,20441,20443,20477,20479,20483,20507,20509,20521,20533,20543,20549,20551,20563,20593,20599,20611,20627,20639,20641,20663,20681,20693,20707,20717,20719,20731,20743,20747,20749,20753,20759,20771,20773,20789,20807,20809,20849,20857,20873,20879,20887,20897,20899,20903,20921,20929,20939,20947,20959,20963,20981,20983,21001,21011,21013,21017,21019,21023,21031,21059,21061,21067,21089,21101,21107,21121,21139,21143,21149,21157,21163,21169,21179,21187,21191,21193,21211,21221,21227,21247,21269,21277,21283,21313,21317,21319,21323,21341,21347,21377,21379,21383,21391,21397,21401,21407,21419,21433,21467,21481,21487,21491,21493,21499,21503,21517,21521,21523,21529,21557,21559,21563,21569,21577,21587,21589,21599,21601,21611,21613,21617,21647,21649,21661,21673,21683,21701,21713,21727,21737,21739,21751,21757,21767,21773,21787,21799,21803,21817,21821,21839,21841,21851,21859,21863,21871,21881,21893,21911,21929,21937,21943,21961,21977,21991,21997,22003,22013,22027,22031,22037,22039,22051,22063,22067,22073,22079,22091,22093,22109,22111,22123,22129,22133,22147,22153,22157,22159,22171,22189,22193,22229,22247,22259,22271,22273,22277,22279,22283,22291,22303,22307,22343,22349,22367,22369,22381,22391,22397,22409,22433,22441,22447,22453,22469,22481,22483,22501,22511,22531,22541,22543,22549,22567,22571,22573,22613,22619,22621,22637,22639,22643,22651,22669,22679,22691,22697,22699,22709,22717,22721,22727,22739,22741,22751,22769,22777,22783,22787,22807,22811,22817,22853,22859,22861,22871,22877,22901,22907,22921,22937,22943,22961,22963,22973,22993,23003,23011,23017,23021,23027,23029,23039,23041,23053,23057,23059,23063,23071,23081,23087,23099,23117,23131,23143,23159,23167,23173,23189,23197,23201,23203,23209,23227,23251,23269,23279,23291,23293,23297,23311,23321,23327,23333,23339,23357,23369,23371,23399,23417,23431,23447,23459,23473,23497,23509,23531,23537,23539,23549,23557,23561,23563,23567,23581,23593,23599,23603,23609,23623,23627,23629,23633,23663,23669,23671,23677,23687,23689,23719,23741,23743,23747,23753,23761,23767,23773,23789,23801,23813,23819,23827,23831,23833,23857,23869,23873,23879,23887,23893,23899,23909,23911,23917,23929,23957,23971,23977,23981,23993,24001,24007,24019,24023,24029,24043,24049,24061,24071,24077,24083,24091,24097,24103,24107,24109,24113,24121,24133,24137,24151,24169,24179,24181,24197,24203,24223,24229,24239,24247,24251,24281,24317,24329,24337,24359,24371,24373,24379,24391,24407,24413,24419,24421,24439,24443,24469,24473,24481,24499,24509,24517,24527,24533,24547,24551,24571,24593,24611,24623,24631,24659,24671,24677,24683,24691,24697,24709,24733,24749,24763,24767,24781,24793,24799,24809,24821,24841,24847,24851,24859,24877,24889,24907,24917,24919,24923,24943,24953,24967,24971,24977,24979,24989,25013,25031,25033,25037,25057,25073,25087,25097,25111,25117,25121,25127,25147,25153,25163,25169,25171,25183,25189,25219,25229,25237,25243,25247,25253,25261,25301,25303,25307,25309,25321,25339,25343,25349,25357,25367,25373,25391,25409,25411,25423,25439,25447,25453,25457,25463,25469,25471,25523,25537,25541,25561,25577,25579,25583,25589,25601,25603,25609,25621,25633,25639,25643,25657,25667,25673,25679,25693,25703,25717,25733,25741,25747,25759,25763,25771,25793,25799,25801,25819,25841,25847,25849,25867,25873,25889,25903,25913,25919,25931,25933,25939,25943,25951,25969,25981,25997,25999,26003,26017,26021,26029,26041,26053,26083,26099,26107,26111,26113,26119,26141,26153,26161,26171,26177,26183,26189,26203,26209,26227,26237,26249,26251,26261,26263,26267,26293,26297,26309,26317,26321,26339,26347,26357,26371,26387,26393,26399,26407,26417,26423,26431,26437,26449,26459,26479,26489,26497,26501,26513,26539,26557,26561,26573,26591,26597,26627,26633,26641,26647,26669,26681,26683,26687,26693,26699,26701,26711,26713,26717,26723,26729,26731,26737,26759,26777,26783,26801,26813,26821,26833,26839,26849,26861,26863,26879,26881,26891,26893,26903,26921,26927,26947,26951,26953,26959,26981,26987,26993,27011,27017,27031,27043,27059,27061,27067,27073,27077,27091,27103,27107,27109,27127,27143,27179,27191,27197,27211,27239,27241,27253,27259,27271,27277,27281,27283,27299,27329,27337,27361,27367,27397,27407,27409,27427,27431,27437,27449,27457,27479,27481,27487,27509,27527,27529,27539,27541,27551,27581,27583,27611,27617,27631,27647,27653,27673,27689,27691,27697,27701,27733,27737,27739,27743,27749,27751,27763,27767,27773,27779,27791,27793,27799,27803,27809,27817,27823,27827,27847,27851,27883,27893,27901,27917,27919,27941,27943,27947,27953,27961,27967,27983,27997,28001,28019,28027,28031,28051,28057,28069,28081,28087,28097,28099,28109,28111,28123,28151,28163,28181,28183,28201,28211,28219,28229,28277,28279,28283,28289,28297,28307,28309,28319,28349,28351,28387,28393,28403,28409,28411,28429,28433,28439,28447,28463,28477,28493,28499,28513,28517,28537,28541,28547,28549,28559,28571,28573,28579,28591,28597,28603,28607,28619,28621,28627,28631,28643,28649,28657,28661,28663,28669,28687,28697,28703,28711,28723,28729,28751,28753,28759,28771,28789,28793,28807,28813,28817,28837,28843,28859,28867,28871,28879,28901,28909,28921,28927,28933,28949,28961,28979,29009,29017,29021,29023,29027,29033,29059,29063,29077,29101,29123,29129,29131,29137,29147,29153,29167,29173,29179,29191,29201,29207,29209,29221,29231,29243,29251,29269,29287,29297,29303,29311,29327,29333,29339,29347,29363,29383,29387,29389,29399,29401,29411,29423,29429,29437,29443,29453,29473,29483,29501,29527,29531,29537,29567,29569,29573,29581,29587,29599,29611,29629,29633,29641,29663,29669,29671,29683,29717,29723,29741,29753,29759,29761,29789,29803,29819,29833,29837,29851,29863,29867,29873,29879,29881,29917,29921,29927,29947,29959,29983,29989,30011,30013,30029,30047,30059,30071,30089,30091,30097,30103,30109,30113,30119,30133,30137,30139,30161,30169,30181,30187,30197,30203,30211,30223,30241,30253,30259,30269,30271,30293,30307,30313,30319,30323,30341,30347,30367,30389,30391,30403,30427,30431,30449,30467,30469,30491,30493,30497,30509,30517,30529,30539,30553,30557,30559,30577,30593,30631,30637,30643,30649,30661,30671,30677,30689,30697,30703,30707,30713,30727,30757,30763,30773,30781,30803,30809,30817,30829,30839,30841,30851,30853,30859,30869,30871,30881,30893,30911,30931,30937,30941,30949,30971,30977,30983,31013,31019,31033,31039,31051,31063,31069,31079,31081,31091,31121,31123,31139,31147,31151,31153,31159,31177,31181,31183,31189,31193,31219,31223,31231,31237,31247,31249,31253,31259,31267,31271,31277,31307,31319,31321,31327,31333,31337,31357,31379,31387,31391,31393,31397,31469,31477,31481,31489,31511,31513,31517,31531,31541,31543,31547,31567,31573,31583,31601,31607,31627,31643,31649,31657,31663,31667,31687,31699,31721,31723,31727,31729,31741,31751,31769,31771,31793,31799,31817,31847,31849,31859,31873,31883,31891,31907,31957,31963,31973,31981,31991,32003,32009,32027,32029,32051,32057,32059,32063,32069,32077,32083,32089,32099,32117,32119,32141,32143,32159,32173,32183,32189,32191,32203,32213,32233,32237,32251,32257,32261,32297,32299,32303,32309,32321,32323,32327,32341,32353,32359,32363,32369,32371,32377,32381,32401,32411,32413,32423,32429,32441,32443,32467,32479,32491,32497,32503,32507,32531,32533,32537,32561,32563,32569,32573,32579,32587,32603,32609,32611,32621,32633,32647,32653,32687,32693,32707,32713,32717,32719,32749,32771,32779,32783,32789,32797,32801,32803,32831,32833,32839,32843,32869,32887,32909,32911,32917,32933,32939,32941,32957,32969,32971,32983,32987,32993,32999,33013,33023,33029,33037,33049,33053,33071,33073,33083,33091,33107,33113,33119,33149,33151,33161,33179,33181,33191,33199,33203,33211,33223,33247,33287,33289,33301,33311,33317,33329,33331,33343,33347,33349,33353,33359,33377,33391,33403,33409,33413,33427,33457,33461,33469,33479,33487,33493,33503,33521,33529,33533,33547,33563,33569,33577,33581,33587,33589,33599,33601,33613,33617,33619,33623,33629,33637,33641,33647,33679,33703,33713,33721,33739,33749,33751,33757,33767,33769,33773,33791,33797,33809,33811,33827,33829,33851,33857,33863,33871,33889,33893,33911,33923,33931,33937,33941,33961,33967,33997,34019,34031,34033,34039,34057,34061,34123,34127,34129,34141,34147,34157,34159,34171,34183,34211,34213,34217,34231,34253,34259,34261,34267,34273,34283,34297,34301,34303,34313,34319,34327,34337,34351,34361,34367,34369,34381,34403,34421,34429,34439,34457,34469,34471,34483,34487,34499,34501,34511,34513,34519,34537,34543,34549,34583,34589,34591,34603,34607,34613,34631,34649,34651,34667,34673,34679,34687,34693,34703,34721,34729,34739,34747,34757,34759,34763,34781,34807,34819,34841,34843,34847,34849,34871,34877,34883,34897,34913,34919,34939,34949,34961,34963,34981,35023,35027,35051,35053,35059,35069,35081,35083,35089,35099,35107,35111,35117,35129,35141,35149,35153,35159,35171,35201,35221,35227,35251,35257,35267,35279,35281,35291,35311,35317,35323,35327,35339,35353,35363,35381,35393,35401,35407,35419,35423,35437,35447,35449,35461,35491,35507,35509,35521,35527,35531,35533,35537,35543,35569,35573,35591,35593,35597,35603,35617,35671,35677,35729,35731,35747,35753,35759,35771,35797,35801,35803,35809,35831,35837,35839,35851,35863,35869,35879,35897,35899,35911,35923,35933,35951,35963,35969,35977,35983,35993,35999,36007,36011,36013,36017,36037,36061,36067,36073,36083,36097,36107,36109,36131,36137,36151,36161,36187,36191,36209,36217,36229,36241,36251,36263,36269,36277,36293,36299,36307,36313,36319,36341,36343,36353,36373,36383,36389,36433,36451,36457,36467,36469,36473,36479,36493,36497,36523,36527,36529,36541,36551,36559,36563,36571,36583,36587,36599,36607,36629,36637,36643,36653,36671,36677,36683,36691,36697,36709,36713,36721,36739,36749,36761,36767,36779,36781,36787,36791,36793,36809,36821,36833,36847,36857,36871,36877,36887,36899,36901,36913,36919,36923,36929,36931,36943,36947,36973,36979,36997,37003,37013,37019,37021,37039,37049,37057,37061,37087,37097,37117,37123,37139,37159,37171,37181,37189,37199,37201,37217,37223,37243,37253,37273,37277,37307,37309,37313,37321,37337,37339,37357,37361,37363,37369,37379,37397,37409,37423,37441,37447,37463,37483,37489,37493,37501,37507,37511,37517,37529,37537,37547,37549,37561,37567,37571,37573,37579,37589,37591,37607,37619,37633,37643,37649,37657,37663,37691,37693,37699,37717,37747,37781,37783,37799,37811,37813,37831,37847,37853,37861,37871,37879,37889,37897,37907,37951,37957,37963,37967,37987,37991,37993,37997,38011,38039,38047,38053,38069,38083,38113,38119,38149,38153,38167,38177,38183,38189,38197,38201,38219,38231,38237,38239,38261,38273,38281,38287,38299,38303,38317,38321,38327,38329,38333,38351,38371,38377,38393,38431,38447,38449,38453,38459,38461,38501,38543,38557,38561,38567,38569,38593,38603,38609,38611,38629,38639,38651,38653,38669,38671,38677,38693,38699,38707,38711,38713,38723,38729,38737,38747,38749,38767,38783,38791,38803,38821,38833,38839,38851,38861,38867,38873,38891,38903,38917,38921,38923,38933,38953,38959,38971,38977,38993,39019,39023,39041,39043,39047,39079,39089,39097,39103,39107,39113,39119,39133,39139,39157,39161,39163,39181,39191,39199,39209,39217,39227,39229,39233,39239,39241,39251,39293,39301,39313,39317,39323,39341,39343,39359,39367,39371,39373,39383,39397,39409,39419,39439,39443,39451,39461,39499,39503,39509,39511,39521,39541,39551,39563,39569,39581,39607,39619,39623,39631,39659,39667,39671,39679,39703,39709,39719,39727,39733,39749,39761,39769,39779,39791,39799,39821,39827,39829,39839,39841,39847,39857,39863,39869,39877,39883,39887,39901,39929,39937,39953,39971,39979,39983,39989,40009,40013,40031,40037,40039,40063,40087,40093,40099,40111,40123,40127,40129,40151,40153,40163,40169,40177,40189,40193,40213,40231,40237,40241,40253,40277,40283,40289,40343,40351,40357,40361,40387,40423,40427,40429,40433,40459,40471,40483,40487,40493,40499,40507,40519,40529,40531,40543,40559,40577,40583,40591,40597,40609,40627,40637,40639,40693,40697,40699,40709,40739,40751,40759,40763,40771,40787,40801,40813,40819,40823,40829,40841,40847,40849,40853,40867,40879,40883,40897,40903,40927,40933,40939,40949,40961,40973,40993,41011,41017,41023,41039,41047,41051,41057,41077,41081,41113,41117,41131,41141,41143,41149,41161,41177,41179,41183,41189,41201,41203,41213,41221,41227,41231,41233,41243,41257,41263,41269,41281,41299,41333,41341,41351,41357,41381,41387,41389,41399,41411,41413,41443,41453,41467,41479,41491,41507,41513,41519,41521,41539,41543,41549,41579,41593,41597,41603,41609,41611,41617,41621,41627,41641,41647,41651,41659,41669,41681,41687,41719,41729,41737,41759,41761,41771,41777,41801,41809,41813,41843,41849,41851,41863,41879,41887,41893,41897,41903,41911,41927,41941,41947,41953,41957,41959,41969,41981,41983,41999,42013,42017,42019,42023,42043,42061,42071,42073,42083,42089,42101,42131,42139,42157,42169,42179,42181,42187,42193,42197,42209,42221,42223,42227,42239,42257,42281,42283,42293,42299,42307,42323,42331,42337,42349,42359,42373,42379,42391,42397,42403,42407,42409,42433,42437,42443,42451,42457,42461,42463,42467,42473,42487,42491,42499,42509,42533,42557,42569,42571,42577,42589,42611,42641,42643,42649,42667,42677,42683,42689,42697,42701,42703,42709,42719,42727,42737,42743,42751,42767,42773,42787,42793,42797,42821,42829,42839,42841,42853,42859,42863,42899,42901,42923,42929,42937,42943,42953,42961,42967,42979,42989,43003,43013,43019,43037,43049,43051,43063,43067,43093,43103,43117,43133,43151,43159,43177,43189,43201,43207,43223,43237,43261,43271,43283,43291,43313,43319,43321,43331,43391,43397,43399,43403,43411,43427,43441,43451,43457,43481,43487,43499,43517,43541,43543,43573,43577,43579,43591,43597,43607,43609,43613,43627,43633,43649,43651,43661,43669,43691,43711,43717,43721,43753,43759,43777,43781,43783,43787,43789,43793,43801,43853,43867,43889,43891,43913,43933,43943,43951,43961,43963,43969,43973,43987,43991,43997,44017,44021,44027,44029,44041,44053,44059,44071,44087,44089,44101,44111,44119,44123,44129,44131,44159,44171,44179,44189,44201,44203,44207,44221,44249,44257,44263,44267,44269,44273,44279,44281,44293,44351,44357,44371,44381,44383,44389,44417,44449,44453,44483,44491,44497,44501,44507,44519,44531,44533,44537,44543,44549,44563,44579,44587,44617,44621,44623,44633,44641,44647,44651,44657,44683,44687,44699,44701,44711,44729,44741,44753,44771,44773,44777,44789,44797,44809,44819,44839,44843,44851,44867,44879,44887,44893,44909,44917,44927,44939,44953,44959,44963,44971,44983,44987,45007,45013,45053,45061,45077,45083,45119,45121,45127,45131,45137,45139,45161,45179,45181,45191,45197,45233,45247,45259,45263,45281,45289,45293,45307,45317,45319,45329,45337,45341,45343,45361,45377,45389,45403,45413,45427,45433,45439,45481,45491,45497,45503,45523,45533,45541,45553,45557,45569,45587,45589,45599,45613,45631,45641,45659,45667,45673,45677,45691,45697,45707,45737,45751,45757,45763,45767,45779,45817,45821,45823,45827,45833,45841,45853,45863,45869,45887,45893,45943,45949,45953,45959,45971,45979,45989,46021,46027,46049,46051,46061,46073,46091,46093,46099,46103,46133,46141,46147,46153,46171,46181,46183,46187,46199,46219,46229,46237,46261,46271,46273,46279,46301,46307,46309,46327,46337,46349,46351,46381,46399,46411,46439,46441,46447,46451,46457,46471,46477,46489,46499,46507,46511,46523,46549,46559,46567,46573,46589,46591,46601,46619,46633,46639,46643,46649,46663,46679,46681,46687,46691,46703,46723,46727,46747,46751,46757,46769,46771,46807,46811,46817,46819,46829,46831,46853,46861,46867,46877,46889,46901,46919,46933,46957,46993,46997,47017,47041,47051,47057,47059,47087,47093,47111,47119,47123,47129,47137,47143,47147,47149,47161,47189,47207,47221,47237,47251,47269,47279,47287,47293,47297,47303,47309,47317,47339,47351,47353,47363,47381,47387,47389,47407,47417,47419,47431,47441,47459,47491,47497,47501,47507,47513,47521,47527,47533,47543,47563,47569,47581,47591,47599,47609,47623,47629,47639,47653,47657,47659,47681,47699,47701,47711,47713,47717,47737,47741,47743,47777,47779,47791,47797,47807,47809,47819,47837,47843,47857,47869,47881,47903,47911,47917,47933,47939,47947,47951,47963,47969,47977,47981,48017,48023,48029,48049,48073,48079,48091,48109,48119,48121,48131,48157,48163,48179,48187,48193,48197,48221,48239,48247,48259,48271,48281,48299,48311,48313,48337,48341,48353,48371,48383,48397,48407,48409,48413,48437,48449,48463,48473,48479,48481,48487,48491,48497,48523,48527,48533,48539,48541,48563,48571,48589,48593,48611,48619,48623,48647,48649,48661,48673,48677,48679,48731,48733,48751,48757,48761,48767,48779,48781,48787,48799,48809,48817,48821,48823,48847,48857,48859,48869,48871,48883,48889,48907,48947,48953,48973,48989,48991,49003,49009,49019,49031,49033,49037,49043,49057,49069,49081,49103,49109,49117,49121,49123,49139,49157,49169,49171,49177,49193,49199,49201,49207,49211,49223,49253,49261,49277,49279,49297,49307,49331,49333,49339,49363,49367,49369,49391,49393,49409,49411,49417,49429,49433,49451,49459,49463,49477,49481,49499,49523,49529,49531,49537,49547,49549,49559,49597,49603,49613,49627,49633,49639,49663,49667,49669,49681,49697,49711,49727,49739,49741,49747,49757,49783,49787,49789,49801,49807,49811,49823,49831,49843,49853,49871,49877,49891,49919,49921,49927,49937,49939,49943,49957,49991,49993,49999,50021,50023,50033,50047,50051,50053,50069,50077,50087,50093,50101,50111,50119,50123,50129,50131,50147,50153,50159,50177,50207,50221,50227,50231,50261,50263,50273,50287,50291,50311,50321,50329,50333,50341,50359,50363,50377,50383,50387,50411,50417,50423,50441,50459,50461,50497,50503,50513,50527,50539,50543,50549,50551,50581,50587,50591,50593,50599,50627,50647,50651,50671,50683,50707,50723,50741,50753,50767,50773,50777,50789,50821,50833,50839,50849,50857,50867,50873,50891,50893,50909,50923,50929,50951,50957,50969,50971,50989,50993,51001,51031,51043,51047,51059,51061,51071,51109,51131,51133,51137,51151,51157,51169,51193,51197,51199,51203,51217,51229,51239,51241,51257,51263,51283,51287,51307,51329,51341,51343,51347,51349,51361,51383,51407,51413,51419,51421,51427,51431,51437,51439,51449,51461,51473,51479,51481,51487,51503,51511,51517,51521,51539,51551,51563,51577,51581,51593,51599,51607,51613,51631,51637,51647,51659,51673,51679,51683,51691,51713,51719,51721,51749,51767,51769,51787,51797,51803,51817,51827,51829,51839,51853,51859,51869,51871,51893,51899,51907,51913,51929,51941,51949,51971,51973,51977,51991,52009,52021,52027,52051,52057,52067,52069,52081,52103,52121,52127,52147,52153,52163,52177,52181,52183,52189,52201,52223,52237,52249,52253,52259,52267,52289,52291,52301,52313,52321,52361,52363,52369,52379,52387,52391,52433,52453,52457,52489,52501,52511,52517,52529,52541,52543,52553,52561,52567,52571,52579,52583,52609,52627,52631,52639,52667,52673,52691,52697,52709,52711,52721,52727,52733,52747,52757,52769,52783,52807,52813,52817,52837,52859,52861,52879,52883,52889,52901,52903,52919,52937,52951,52957,52963,52967,52973,52981,52999,53003,53017,53047,53051,53069,53077,53087,53089,53093,53101,53113,53117,53129,53147,53149,53161,53171,53173,53189,53197,53201,53231,53233,53239,53267,53269,53279,53281,53299,53309,53323,53327,53353,53359,53377,53381,53401,53407,53411,53419,53437,53441,53453,53479,53503,53507,53527,53549,53551,53569,53591,53593,53597,53609,53611,53617,53623,53629,53633,53639,53653,53657,53681,53693,53699,53717,53719,53731,53759,53773,53777,53783,53791,53813,53819,53831,53849,53857,53861,53881,53887,53891,53897,53899,53917,53923,53927,53939,53951,53959,53987,53993,54001,54011,54013,54037,54049,54059,54083,54091,54101,54121,54133,54139,54151,54163,54167,54181,54193,54217,54251,54269,54277,54287,54293,54311,54319,54323,54331,54347,54361,54367,54371,54377,54401,54403,54409,54413,54419,54421,54437,54443,54449,54469,54493,54497,54499,54503,54517,54521,54539,54541,54547,54559,54563,54577,54581,54583,54601,54617,54623,54629,54631,54647,54667,54673,54679,54709,54713,54721,54727,54751,54767,54773,54779,54787,54799,54829,54833,54851,54869,54877,54881,54907,54917,54919,54941,54949,54959,54973,54979,54983,55001,55009,55021,55049,55051,55057,55061,55073,55079,55103,55109,55117,55127,55147,55163,55171,55201,55207,55213,55217,55219,55229,55243,55249,55259,55291,55313,55331,55333,55337,55339,55343,55351,55373,55381,55399,55411,55439,55441,55457,55469,55487,55501,55511,55529,55541,55547,55579,55589,55603,55609,55619,55621,55631,55633,55639,55661,55663,55667,55673,55681,55691,55697,55711,55717,55721,55733,55763,55787,55793,55799,55807,55813,55817,55819,55823,55829,55837,55843,55849,55871,55889,55897,55901,55903,55921,55927,55931,55933,55949,55967,55987,55997,56003,56009,56039,56041,56053,56081,56087,56093,56099,56101,56113,56123,56131,56149,56167,56171,56179,56197,56207,56209,56237,56239,56249,56263,56267,56269,56299,56311,56333,56359,56369,56377,56383,56393,56401,56417,56431,56437,56443,56453,56467,56473,56477,56479,56489,56501,56503,56509,56519,56527,56531,56533,56543,56569,56591,56597,56599,56611,56629,56633,56659,56663,56671,56681,56687,56701,56711,56713,56731,56737,56747,56767,56773,56779,56783,56807,56809,56813,56821,56827,56843,56857,56873,56891,56893,56897,56909,56911,56921,56923,56929,56941,56951,56957,56963,56983,56989,56993,56999,57037,57041,57047,57059,57073,57077,57089,57097,57107,57119,57131,57139,57143,57149,57163,57173,57179,57191,57193,57203,57221,57223,57241,57251,57259,57269,57271,57283,57287,57301,57329,57331,57347,57349,57367,57373,57383,57389,57397,57413,57427,57457,57467,57487,57493,57503,57527,57529,57557,57559,57571,57587,57593,57601,57637,57641,57649,57653,57667,57679,57689,57697,57709,57713,57719,57727,57731,57737,57751,57773,57781,57787,57791,57793,57803,57809,57829,57839,57847,57853,57859,57881,57899,57901,57917,57923,57943,57947,57973,57977,57991,58013,58027,58031,58043,58049,58057,58061,58067,58073,58099,58109,58111,58129,58147,58151,58153,58169,58171,58189,58193,58199,58207,58211,58217,58229,58231,58237,58243,58271,58309,58313,58321,58337,58363,58367,58369,58379,58391,58393,58403,58411,58417,58427,58439,58441,58451,58453,58477,58481,58511,58537,58543,58549,58567,58573,58579,58601,58603,58613,58631,58657,58661,58679,58687,58693,58699,58711,58727,58733,58741,58757,58763,58771,58787,58789,58831,58889,58897,58901,58907,58909,58913,58921,58937,58943,58963,58967,58979,58991,58997,59009,59011,59021,59023,59029,59051,59053,59063,59069,59077,59083,59093,59107,59113,59119,59123,59141,59149,59159,59167,59183,59197,59207,59209,59219,59221,59233,59239,59243,59263,59273,59281,59333,59341,59351,59357,59359,59369,59377,59387,59393,59399,59407,59417,59419,59441,59443,59447,59453,59467,59471,59473,59497,59509,59513,59539,59557,59561,59567,59581,59611,59617,59621,59627,59629,59651,59659,59663,59669,59671,59693,59699,59707,59723,59729,59743,59747,59753,59771,59779,59791,59797,59809,59833,59863,59879,59887,59921,59929,59951,59957,59971,59981,59999,60013,60017,60029,60037,60041,60077,60083,60089,60091,60101,60103,60107,60127,60133,60139,60149,60161,60167,60169,60209,60217,60223,60251,60257,60259,60271,60289,60293,60317,60331,60337,60343,60353,60373,60383,60397,60413,60427,60443,60449,60457,60493,60497,60509,60521,60527,60539,60589,60601,60607,60611,60617,60623,60631,60637,60647,60649,60659,60661,60679,60689,60703,60719,60727,60733,60737,60757,60761,60763,60773,60779,60793,60811,60821,60859,60869,60887,60889,60899,60901,60913,60917,60919,60923,60937,60943,60953,60961,61001,61007,61027,61031,61043,61051,61057,61091,61099,61121,61129,61141,61151,61153,61169,61211,61223,61231,61253,61261,61283,61291,61297,61331,61333,61339,61343,61357,61363,61379,61381,61403,61409,61417,61441,61463,61469,61471,61483,61487,61493,61507,61511,61519,61543,61547,61553,61559,61561,61583,61603,61609,61613,61627,61631,61637,61643,61651,61657,61667,61673,61681,61687,61703,61717,61723,61729,61751,61757,61781,61813,61819,61837,61843,61861,61871,61879,61909,61927,61933,61949,61961,61967,61979,61981,61987,61991,62003,62011,62017,62039,62047,62053,62057,62071,62081,62099,62119,62129,62131,62137,62141,62143,62171,62189,62191,62201,62207,62213,62219,62233,62273,62297,62299,62303,62311,62323,62327,62347,62351,62383,62401,62417,62423,62459,62467,62473,62477,62483,62497,62501,62507,62533,62539,62549,62563,62581,62591,62597,62603,62617,62627,62633,62639,62653,62659,62683,62687,62701,62723,62731,62743,62753,62761,62773,62791,62801,62819,62827,62851,62861,62869,62873,62897,62903,62921,62927,62929,62939,62969,62971,62981,62983,62987,62989,63029,63031,63059,63067,63073,63079,63097,63103,63113,63127,63131,63149,63179,63197,63199,63211,63241,63247,63277,63281,63299,63311,63313,63317,63331,63337,63347,63353,63361,63367,63377,63389,63391,63397,63409,63419,63421,63439,63443,63463,63467,63473,63487,63493,63499,63521,63527,63533,63541,63559,63577,63587,63589,63599,63601,63607,63611,63617,63629,63647,63649,63659,63667,63671,63689,63691,63697,63703,63709,63719,63727,63737,63743,63761,63773,63781,63793,63799,63803,63809,63823,63839,63841,63853,63857,63863,63901,63907,63913,63929,63949,63977,63997,64007,64013,64019,64033,64037,64063,64067,64081,64091,64109,64123,64151,64153,64157,64171,64187,64189,64217,64223,64231,64237,64271,64279,64283,64301,64303,64319,64327,64333,64373,64381,64399,64403,64433,64439,64451,64453,64483,64489,64499,64513,64553,64567,64577,64579,64591,64601,64609,64613,64621,64627,64633,64661,64663,64667,64679,64693,64709,64717,64747,64763,64781,64783,64793,64811,64817,64849,64853,64871,64877,64879,64891,64901,64919,64921,64927,64937,64951,64969,64997,65003,65011,65027,65029,65033,65053,65063,65071,65089,65099,65101,65111,65119,65123,65129,65141,65147,65167,65171,65173,65179,65183,65203,65213,65239,65257,65267,65269,65287,65293,65309,65323,65327,65353,65357,65371,65381,65393,65407,65413,65419,65423,65437,65447,65449,65479,65497,65519,65521,65537,65539,65543,65551,65557,65563,65579,65581,65587,65599,65609,65617,65629,65633,65647,65651,65657,65677,65687,65699,65701,65707,65713,65717,65719,65729,65731,65761,65777,65789,65809,65827,65831,65837,65839,65843,65851,65867,65881,65899,65921,65927,65929,65951,65957,65963,65981,65983,65993,66029,66037,66041,66047,66067,66071,66083,66089,66103,66107,66109,66137,66161,66169,66173,66179,66191,66221,66239,66271,66293,66301,66337,66343,66347,66359,66361,66373,66377,66383,66403,66413,66431,66449,66457,66463,66467,66491,66499,66509,66523,66529,66533,66541,66553,66569,66571,66587,66593,66601,66617,66629,66643,66653,66683,66697,66701,66713,66721,66733,66739,66749,66751,66763,66791,66797,66809,66821,66841,66851,66853,66863,66877,66883,66889,66919,66923,66931,66943,66947,66949,66959,66973,66977,67003,67021,67033,67043,67049,67057,67061,67073,67079,67103,67121,67129,67139,67141,67153,67157,67169,67181,67187,67189,67211,67213,67217,67219,67231,67247,67261,67271,67273,67289,67307,67339,67343,67349,67369,67391,67399,67409,67411,67421,67427,67429,67433,67447,67453,67477,67481,67489,67493,67499,67511,67523,67531,67537,67547,67559,67567,67577,67579,67589,67601,67607,67619,67631,67651,67679,67699,67709,67723,67733,67741,67751,67757,67759,67763,67777,67783,67789,67801,67807,67819,67829,67843,67853,67867,67883,67891,67901,67927,67931,67933,67939,67943,67957,67961,67967,67979,67987,67993,68023,68041,68053,68059,68071,68087,68099,68111,68113,68141,68147,68161,68171,68207,68209,68213,68219,68227,68239,68261,68279,68281,68311,68329,68351,68371,68389,68399,68437,68443,68447,68449,68473,68477,68483,68489,68491,68501,68507,68521,68531,68539,68543,68567,68581,68597,68611,68633,68639,68659,68669,68683,68687,68699,68711,68713,68729,68737,68743,68749,68767,68771,68777,68791,68813,68819,68821,68863,68879,68881,68891,68897,68899,68903,68909,68917,68927,68947,68963,68993,69001,69011,69019,69029,69031,69061,69067,69073,69109,69119,69127,69143,69149,69151,69163,69191,69193,69197,69203,69221,69233,69239,69247,69257,69259,69263,69313,69317,69337,69341,69371,69379,69383,69389,69401,69403,69427,69431,69439,69457,69463,69467,69473,69481,69491,69493,69497,69499,69539,69557,69593,69623,69653,69661,69677,69691,69697,69709,69737,69739,69761,69763,69767,69779,69809,69821,69827,69829,69833,69847,69857,69859,69877,69899,69911,69929,69931,69941,69959,69991,69997,70001,70003,70009,70019,70039,70051,70061,70067,70079,70099,70111,70117,70121,70123,70139,70141,70157,70163,70177,70181,70183,70199,70201,70207,70223,70229,70237,70241,70249,70271,70289,70297,70309,70313,70321,70327,70351,70373,70379,70381,70393,70423,70429,70439,70451,70457,70459,70481,70487,70489,70501,70507,70529,70537,70549,70571,70573,70583,70589,70607,70619,70621,70627,70639,70657,70663,70667,70687,70709,70717,70729,70753,70769,70783,70793,70823,70841,70843,70849,70853,70867,70877,70879,70891,70901,70913,70919,70921,70937,70949,70951,70957,70969,70979,70981,70991,70997,70999,71011,71023,71039,71059,71069,71081,71089,71119,71129,71143,71147,71153,71161,71167,71171,71191,71209,71233,71237,71249,71257,71261,71263,71287,71293,71317,71327,71329,71333,71339,71341,71347,71353,71359,71363,71387,71389,71399,71411,71413,71419,71429,71437,71443,71453,71471,71473,71479,71483,71503,71527,71537,71549,71551,71563,71569,71593,71597,71633,71647,71663,71671,71693,71699,71707,71711,71713,71719,71741,71761,71777,71789,71807,71809,71821,71837,71843,71849,71861,71867,71879,71881,71887,71899,71909,71917,71933,71941,71947,71963,71971,71983,71987,71993,71999,72019,72031,72043,72047,72053,72073,72077,72089,72091,72101,72103,72109,72139,72161,72167,72169,72173,72211,72221,72223,72227,72229,72251,72253,72269,72271,72277,72287,72307,72313,72337,72341,72353,72367,72379,72383,72421,72431,72461,72467,72469,72481,72493,72497,72503,72533,72547,72551,72559,72577,72613,72617,72623,72643,72647,72649,72661,72671,72673,72679,72689,72701,72707,72719,72727,72733,72739,72763,72767,72797,72817,72823,72859,72869,72871,72883,72889,72893,72901,72907,72911,72923,72931,72937,72949,72953,72959,72973,72977,72997,73009,73013,73019,73037,73039,73043,73061,73063,73079,73091,73121,73127,73133,73141,73181,73189,73237,73243,73259,73277,73291,73303,73309,73327,73331,73351,73361,73363,73369,73379,73387,73417,73421,73433,73453,73459,73471,73477,73483,73517,73523,73529,73547,73553,73561,73571,73583,73589,73597,73607,73609,73613,73637,73643,73651,73673,73679,73681,73693,73699,73709,73721,73727,73751,73757,73771,73783,73819,73823,73847,73849,73859,73867,73877,73883,73897,73907,73939,73943,73951,73961,73973,73999,74017,74021,74027,74047,74051,74071,74077,74093,74099,74101,74131,74143,74149,74159,74161,74167,74177,74189,74197,74201,74203,74209,74219,74231,74257,74279,74287,74293,74297,74311,74317,74323,74353,74357,74363,74377,74381,74383,74411,74413,74419,74441,74449,74453,74471,74489,74507,74509,74521,74527,74531,74551,74561,74567,74573,74587,74597,74609,74611,74623,74653,74687,74699,74707,74713,74717,74719,74729,74731,74747,74759,74761,74771,74779,74797,74821,74827,74831,74843,74857,74861,74869,74873,74887,74891,74897,74903,74923,74929,74933,74941,74959,75011,75013,75017,75029,75037,75041,75079,75083,75109,75133,75149,75161,75167,75169,75181,75193,75209,75211,75217,75223,75227,75239,75253,75269,75277,75289,75307,75323,75329,75337,75347,75353,75367,75377,75389,75391,75401,75403,75407,75431,75437,75479,75503,75511,75521,75527,75533,75539,75541,75553,75557,75571,75577,75583,75611,75617,75619,75629,75641,75653,75659,75679,75683,75689,75703,75707,75709,75721,75731,75743,75767,75773,75781,75787,75793,75797,75821,75833,75853,75869,75883,75913,75931,75937,75941,75967,75979,75983,75989,75991,75997,76001,76003,76031,76039,76079,76081,76091,76099,76103,76123,76129,76147,76157,76159,76163,76207,76213,76231,76243,76249,76253,76259,76261,76283,76289,76303,76333,76343,76367,76369,76379,76387,76403,76421,76423,76441,76463,76471,76481,76487,76493,76507,76511,76519,76537,76541,76543,76561,76579,76597,76603,76607,76631,76649,76651,76667,76673,76679,76697,76717,76733,76753,76757,76771,76777,76781,76801,76819,76829,76831,76837,76847,76871,76873,76883,76907,76913,76919,76943,76949,76961,76963,76991,77003,77017,77023,77029,77041,77047,77069,77081,77093,77101,77137,77141,77153,77167,77171,77191,77201,77213,77237,77239,77243,77249,77261,77263,77267,77269,77279,77291,77317,77323,77339,77347,77351,77359,77369,77377,77383,77417,77419,77431,77447,77471,77477,77479,77489,77491,77509,77513,77521,77527,77543,77549,77551,77557,77563,77569,77573,77587,77591,77611,77617,77621,77641,77647,77659,77681,77687,77689,77699,77711,77713,77719,77723,77731,77743,77747,77761,77773,77783,77797,77801,77813,77839,77849,77863,77867,77893,77899,77929,77933,77951,77969,77977,77983,77999,78007,78017,78031,78041,78049,78059,78079,78101,78121,78137,78139,78157,78163,78167,78173,78179,78191,78193,78203,78229,78233,78241,78259,78277,78283,78301,78307,78311,78317,78341,78347,78367,78401,78427,78437,78439,78467,78479,78487,78497,78509,78511,78517,78539,78541,78553,78569,78571,78577,78583,78593,78607,78623,78643,78649,78653,78691,78697,78707,78713,78721,78737,78779,78781,78787,78791,78797,78803,78809,78823,78839,78853,78857,78877,78887,78889,78893,78901,78919,78929,78941,78977,78979,78989,79031,79039,79043,79063,79087,79103,79111,79133,79139,79147,79151,79153,79159,79181,79187,79193,79201,79229,79231,79241,79259,79273,79279,79283,79301,79309,79319,79333,79337,79349,79357,79367,79379,79393,79397,79399,79411,79423,79427,79433,79451,79481,79493,79531,79537,79549,79559,79561,79579,79589,79601,79609,79613,79621,79627,79631,79633,79657,79669,79687,79691,79693,79697,79699,79757,79769,79777,79801,79811,79813,79817,79823,79829,79841,79843,79847,79861,79867,79873,79889,79901,79903,79907,79939,79943,79967,79973,79979,79987,79997,79999,80021,80039,80051,80071,80077,80107,80111,80141,80147,80149,80153,80167,80173,80177,80191,80207,80209,80221,80231,80233,80239,80251,80263,80273,80279,80287,80309,80317,80329,80341,80347,80363,80369,80387,80407,80429,80447,80449,80471,80473,80489,80491,80513,80527,80537,80557,80567,80599,80603,80611,80621,80627,80629,80651,80657,80669,80671,80677,80681,80683,80687,80701,80713,80737,80747,80749,80761,80777,80779,80783,80789,80803,80809,80819,80831,80833,80849,80863,80897,80909,80911,80917,80923,80929,80933,80953,80963,80989,81001,81013,81017,81019,81023,81031,81041,81043,81047,81049,81071,81077,81083,81097,81101,81119,81131,81157,81163,81173,81181,81197,81199,81203,81223,81233,81239,81281,81283,81293,81299,81307,81331,81343,81349,81353,81359,81371,81373,81401,81409,81421,81439,81457,81463,81509,81517,81527,81533,81547,81551,81553,81559,81563,81569,81611,81619,81629,81637,81647,81649,81667,81671,81677,81689,81701,81703,81707,81727,81737,81749,81761,81769,81773,81799,81817,81839,81847,81853,81869,81883,81899,81901,81919,81929,81931,81937,81943,81953,81967,81971,81973,82003,82007,82009,82013,82021,82031,82037,82039,82051,82067,82073,82129,82139,82141,82153,82163,82171,82183,82189,82193,82207,82217,82219,82223,82231,82237,82241,82261,82267,82279,82301,82307,82339,82349,82351,82361,82373,82387,82393,82421,82457,82463,82469,82471,82483,82487,82493,82499,82507,82529,82531,82549,82559,82561,82567,82571,82591,82601,82609,82613,82619,82633,82651,82657,82699,82721,82723,82727,82729,82757,82759,82763,82781,82787,82793,82799,82811,82813,82837,82847,82883,82889,82891,82903,82913,82939,82963,82981,82997,83003,83009,83023,83047,83059,83063,83071,83077,83089,83093,83101,83117,83137,83177,83203,83207,83219,83221,83227,83231,83233,83243,83257,83267,83269,83273,83299,83311,83339,83341,83357,83383,83389,83399,83401,83407,83417,83423,83431,83437,83443,83449,83459,83471,83477,83497,83537,83557,83561,83563,83579,83591,83597,83609,83617,83621,83639,83641,83653,83663,83689,83701,83717,83719,83737,83761,83773,83777,83791,83813,83833,83843,83857,83869,83873,83891,83903,83911,83921,83933,83939,83969,83983,83987,84011,84017,84047,84053,84059,84061,84067,84089,84121,84127,84131,84137,84143,84163,84179,84181,84191,84199,84211,84221,84223,84229,84239,84247,84263,84299,84307,84313,84317,84319,84347,84349,84377,84389,84391,84401,84407,84421,84431,84437,84443,84449,84457,84463,84467,84481,84499,84503,84509,84521,84523,84533,84551,84559,84589,84629,84631,84649,84653,84659,84673,84691,84697,84701,84713,84719,84731,84737,84751,84761,84787,84793,84809,84811,84827,84857,84859,84869,84871,84913,84919,84947,84961,84967,84977,84979,84991,85009,85021,85027,85037,85049,85061,85081,85087,85091,85093,85103,85109,85121,85133,85147,85159,85193,85199,85201,85213,85223,85229,85237,85243,85247,85259,85297,85303,85313,85331,85333,85361,85363,85369,85381,85411,85427,85429,85439,85447,85451,85453,85469,85487,85513,85517,85523,85531,85549,85571,85577,85597,85601,85607,85619,85621,85627,85639,85643,85661,85667,85669,85691,85703,85711,85717,85733,85751,85781,85793,85817,85819,85829,85831,85837,85843,85847,85853,85889,85903,85909,85931,85933,85991,85999,86011,86017,86027,86029,86069,86077,86083,86111,86113,86117,86131,86137,86143,86161,86171,86179,86183,86197,86201,86209,86239,86243,86249,86257,86263,86269,86287,86291,86293,86297,86311,86323,86341,86351,86353,86357,86369,86371,86381,86389,86399,86413,86423,86441,86453,86461,86467,86477,86491,86501,86509,86531,86533,86539,86561,86573,86579,86587,86599,86627,86629,86677,86689,86693,86711,86719,86729,86743,86753,86767,86771,86783,86813,86837,86843,86851,86857,86861,86869,86923,86927,86929,86939,86951,86959,86969,86981,86993,87011,87013,87037,87041,87049,87071,87083,87103,87107,87119,87121,87133,87149,87151,87179,87181,87187,87211,87221,87223,87251,87253,87257,87277,87281,87293,87299,87313,87317,87323,87337,87359,87383,87403,87407,87421,87427,87433,87443,87473,87481,87491,87509,87511,87517,87523,87539,87541,87547,87553,87557,87559,87583,87587,87589,87613,87623,87629,87631,87641,87643,87649,87671,87679,87683,87691,87697,87701,87719,87721,87739,87743,87751,87767,87793,87797,87803,87811,87833,87853,87869,87877,87881,87887,87911,87917,87931,87943,87959,87961,87973,87977,87991,88001,88003,88007,88019,88037,88069,88079,88093,88117,88129,88169,88177,88211,88223,88237,88241,88259,88261,88289,88301,88321,88327,88337,88339,88379,88397,88411,88423,88427,88463,88469,88471,88493,88499,88513,88523,88547,88589,88591,88607,88609,88643,88651,88657,88661,88663,88667,88681,88721,88729,88741,88747,88771,88789,88793,88799,88801,88807,88811,88813,88817,88819,88843,88853,88861,88867,88873,88883,88897,88903,88919,88937,88951,88969,88993,88997,89003,89009,89017,89021,89041,89051,89057,89069,89071,89083,89087,89101,89107,89113,89119,89123,89137,89153,89189,89203,89209,89213,89227,89231,89237,89261,89269,89273,89293,89303,89317,89329,89363,89371,89381,89387,89393,89399,89413,89417,89431,89443,89449,89459,89477,89491,89501,89513,89519,89521,89527,89533,89561,89563,89567,89591,89597,89599,89603,89611,89627,89633,89653,89657,89659,89669,89671,89681,89689,89753,89759,89767,89779,89783,89797,89809,89819,89821,89833,89839,89849,89867,89891,89897,89899,89909,89917,89923,89939,89959,89963,89977,89983,89989,90001,90007,90011,90017,90019,90023,90031,90053,90059,90067,90071,90073,90089,90107,90121,90127,90149,90163,90173,90187,90191,90197,90199,90203,90217,90227,90239,90247,90263,90271,90281,90289,90313,90353,90359,90371,90373,90379,90397,90401,90403,90407,90437,90439,90469,90473,90481,90499,90511,90523,90527,90529,90533,90547,90583,90599,90617,90619,90631,90641,90647,90659,90677,90679,90697,90703,90709,90731,90749,90787,90793,90803,90821,90823,90833,90841,90847,90863,90887,90901,90907,90911,90917,90931,90947,90971,90977,90989,90997,91009,91019,91033,91079,91081,91097,91099,91121,91127,91129,91139,91141,91151,91153,91159,91163,91183,91193,91199,91229,91237,91243,91249,91253,91283,91291,91297,91303,91309,91331,91367,91369,91373,91381,91387,91393,91397,91411,91423,91433,91453,91457,91459,91463,91493,91499,91513,91529,91541,91571,91573,91577,91583,91591,91621,91631,91639,91673,91691,91703,91711,91733,91753,91757,91771,91781,91801,91807,91811,91813,91823,91837,91841,91867,91873,91909,91921,91939,91943,91951,91957,91961,91967,91969,91997,92003,92009,92033,92041,92051,92077,92083,92107,92111,92119,92143,92153,92173,92177,92179,92189,92203,92219,92221,92227,92233,92237,92243,92251,92269,92297,92311,92317,92333,92347,92353,92357,92363,92369,92377,92381,92383,92387,92399,92401,92413,92419,92431,92459,92461,92467,92479,92489,92503,92507,92551,92557,92567,92569,92581,92593,92623,92627,92639,92641,92647,92657,92669,92671,92681,92683,92693,92699,92707,92717,92723,92737,92753,92761,92767,92779,92789,92791,92801,92809,92821,92831,92849,92857,92861,92863,92867,92893,92899,92921,92927,92941,92951,92957,92959,92987,92993,93001,93047,93053,93059,93077,93083,93089,93097,93103,93113,93131,93133,93139,93151,93169,93179,93187,93199,93229,93239,93241,93251,93253,93257,93263,93281,93283,93287,93307,93319,93323,93329,93337,93371,93377,93383,93407,93419,93427,93463,93479,93481,93487,93491,93493,93497,93503,93523,93529,93553,93557,93559,93563,93581,93601,93607,93629,93637,93683,93701,93703,93719,93739,93761,93763,93787,93809,93811,93827,93851,93871,93887,93889,93893,93901,93911,93913,93923,93937,93941,93949,93967,93971,93979,93983,93997,94007,94009,94033,94049,94057,94063,94079,94099,94109,94111,94117,94121,94151,94153,94169,94201,94207,94219,94229,94253,94261,94273,94291,94307,94309,94321,94327,94331,94343,94349,94351,94379,94397,94399,94421,94427,94433,94439,94441,94447,94463,94477,94483,94513,94529,94531,94541,94543,94547,94559,94561,94573,94583,94597,94603,94613,94621,94649,94651,94687,94693,94709,94723,94727,94747,94771,94777,94781,94789,94793,94811,94819,94823,94837,94841,94847,94849,94873,94889,94903,94907,94933,94949,94951,94961,94993,94999,95003,95009,95021,95027,95063,95071,95083,95087,95089,95093,95101,95107,95111,95131,95143,95153,95177,95189,95191,95203,95213,95219,95231,95233,95239,95257,95261,95267,95273,95279,95287,95311,95317,95327,95339,95369,95383,95393,95401,95413,95419,95429,95441,95443,95461,95467,95471,95479,95483,95507,95527,95531,95539,95549,95561,95569,95581,95597,95603,95617,95621,95629,95633,95651,95701,95707,95713,95717,95723,95731,95737,95747,95773,95783,95789,95791,95801,95803,95813,95819,95857,95869,95873,95881,95891,95911,95917,95923,95929,95947,95957,95959,95971,95987,95989,96001,96013,96017,96043,96053,96059,96079,96097,96137,96149,96157,96167,96179,96181,96199,96211,96221,96223,96233,96259,96263,96269,96281,96289,96293,96323,96329,96331,96337,96353,96377,96401,96419,96431,96443,96451,96457,96461,96469,96479,96487,96493,96497,96517,96527,96553,96557,96581,96587,96589,96601,96643,96661,96667,96671,96697,96703,96731,96737,96739,96749,96757,96763,96769,96779,96787,96797,96799,96821,96823,96827,96847,96851,96857,96893,96907,96911,96931,96953,96959,96973,96979,96989,96997,97001,97003,97007,97021,97039,97073,97081,97103,97117,97127,97151,97157,97159,97169,97171,97177,97187,97213,97231,97241,97259,97283,97301,97303,97327,97367,97369,97373,97379,97381,97387,97397,97423,97429,97441,97453,97459,97463,97499,97501,97511,97523,97547,97549,97553,97561,97571,97577,97579,97583,97607,97609,97613,97649,97651,97673,97687,97711,97729,97771,97777,97787,97789,97813,97829,97841,97843,97847,97849,97859,97861,97871,97879,97883,97919,97927,97931,97943,97961,97967,97973,97987,98009,98011,98017,98041,98047,98057,98081,98101,98123,98129,98143,98179,98207,98213,98221,98227,98251,98257,98269,98297,98299,98317,98321,98323,98327,98347,98369,98377,98387,98389,98407,98411,98419,98429,98443,98453,98459,98467,98473,98479,98491,98507,98519,98533,98543,98561,98563,98573,98597,98621,98627,98639,98641,98663,98669,98689,98711,98713,98717,98729,98731,98737,98773,98779,98801,98807,98809,98837,98849,98867,98869,98873,98887,98893,98897,98899,98909,98911,98927,98929,98939,98947,98953,98963,98981,98993,98999,99013,99017,99023,99041,99053,99079,99083,99089,99103,99109,99119,99131,99133,99137,99139,99149,99173,99181,99191,99223,99233,99241,99251,99257,99259,99277,99289,99317,99347,99349,99367,99371,99377,99391,99397,99401,99409,99431,99439,99469,99487,99497,99523,99527,99529,99551,99559,99563,99571,99577,99581,99607,99611,99623,99643,99661,99667,99679,99689,99707,99709,99713,99719,99721,99733,99761,99767,99787,99793,99809,99817,99823,99829,99833,99839,99859,99871,99877,99881,99901,99907,99923,99929,99961,99971,99989,99991]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
noncomputable def a088647h4c_P : ℕ := a088647h4c_prod a088647h4c_gs

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_R0 : List (ℕ × List (ℕ × ℕ)) := [
  (70000005075871,[]),
  (70000007117911,[(72035904151081,434807),(76659445683691,3008273)]),
  (70000007628421,[(81379063156261,121909)]),
  (70000008138931,[]),
  (70000009670461,[(82071361172671,886867)]),
  (70000000991791,[]),
  (70000001502301,[(86314007110201,198127)]),
  (70000003544341,[(99377512845481,20737487)]),
  (70000004565361,[(76792105791271,305377)]),
  (70000005135931,[(80282190619501,118751),(83982690252331,1076401)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_R1 : List (ℕ × List (ℕ × ℕ)) := [
  (70000005646441,[(74490709924501,3571501)]),
  (70000007688481,[]),
  (70000008198991,[]),
  (70000008709501,[]),
  (70000000541341,[(94298053780801,127529)]),
  (70000001562361,[]),
  (70000002072871,[(81430058570731,1642843),(96740534251231,353359)]),
  (70000004114911,[]),
  (70000005286081,[]),
  (70000006817611,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_R2 : List (ℕ × List (ℕ × ℕ)) := [
  (70000007838631,[(91282834844071,1225507),(96164174737501,5786441)]),
  (70000008349141,[]),
  (70000000691491,[(85603474907821,364879)]),
  (70000001712511,[]),
  (70000002223021,[]),
  (70000004265061,[]),
  (70000004775571,[]),
  (70000005346141,[]),
  (70000005856651,[]),
  (70000007388181,[(70416938863141,476977)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_R3 : List (ℕ × List (ℕ × ℕ)) := [
  (70000008409201,[(71985166363981,5604037),(74828494691821,197713)]),
  (70000008919711,[]),
  (70000001262061,[]),
  (70000002283081,[]),
  (70000002793591,[]),
  (70000004835631,[(98670785023681,131939)]),
  (70000006397191,[(99602519407261,264301)]),
  (70000007418211,[(98170632791101,3564461)]),
  (70000007928721,[(74231206700521,2674979)]),
  (70000000271071,[(91170466067551,1793887),(97887481993171,1275661)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_R4 : List (ℕ × List (ℕ × ℕ)) := [
  (70000000781581,[]),
  (70000001292091,[(90331337206981,568807)]),
  (70000002823621,[(73726992309841,8532191)]),
  (70000003844641,[(79867566379471,218629)]),
  (70000004355151,[]),
  (70000006967761,[(80668909391941,12375661)]),
  (70000007988781,[]),
  (70000008499291,[]),
  (70000000841641,[]),
  (70000001352151,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_R5 : List (ℕ × List (ℕ × ℕ)) := [
  (70000001862661,[]),
  (70000003394191,[]),
  (70000004415211,[]),
  (70000004925721,[(88731309077281,68225939)]),
  (70000005976771,[(80251637436841,4039733)]),
  (70000006487281,[]),
  (70000006997791,[(86627943072541,131797),(90588239202331,1570291)]),
  (70000008529321,[]),
  (70000009550341,[(74501170094221,235519),(91133849317381,347887)]),
  (70000000361161,[(90322305864661,767089)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_R6 : List (ℕ × List (ℕ × ℕ)) := [
  (70000002403201,[]),
  (70000003424221,[]),
  (70000003934731,[(70875371858161,110069),(97247209119931,158047)]),
  (70000005496291,[(80622203913121,139907),(88621528556431,2128823)]),
  (70000007538331,[(73129505820241,1629431),(78850945564261,443551)]),
  (70000008559351,[]),
  (70000009069861,[(72103988227141,1678531)]),
  (70000001412211,[]),
  (70000001922721,[]),
  (70000002433231,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_R7 : List (ℕ × List (ℕ × ℕ)) := [
  (70000003964761,[]),
  (70000004985781,[(91836461197351,3812623)]),
  (70000005018121,[]),
  (70000006039141,[(78482307346621,960703)]),
  (70000006549651,[]),
  (70000008591691,[(70786789246351,116027)]),
  (70000009612711,[(94793649113341,285643)]),
  (70000000423531,[]),
  (70000002465571,[(79586652278311,155833)]),
  (70000002976081,[(71285861780311,1035479)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_R8 : List (ℕ × List (ℕ × ℕ)) := [
  (70000003486591,[]),
  (70000005168271,[(88914400668271,128113)]),
  (70000006189291,[(77972714883241,189613)]),
  (70000006699801,[]),
  (70000008741841,[(82621536360541,3300181)]),
  (70000009252351,[(76471933411051,1182031)]),
  (70000000063171,[(77269549129951,258143)]),
  (70000001594701,[(79300656047791,2342623),(82165653483091,225509)]),
  (70000002615721,[]),
  (70000003126231,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_R9 : List (ℕ × List (ℕ × ℕ)) := [
  (70000005738841,[]),
  (70000006759861,[]),
  (70000007270371,[(73338446574571,1215167),(74909922450541,3010291)]),
  (70000009312411,[(95816849711761,507197)]),
  (70000000123231,[(70250116329571,1063471)]),
  (70000000633741,[(78949856098291,7941781),(81588530666821,171559)]),
  (70000002165271,[(92638564541701,747499)]),
  (70000003186291,[(90177143129251,709043)]),
  (70000003696801,[(85809150139891,1104811),(86339044204591,2567977)]),
  (70000005258361,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_R10 : List (ℕ × List (ℕ × ℕ)) := [
  (70000005768871,[]),
  (70000007300401,[]),
  (70000008321421,[]),
  (70000008831931,[]),
  (70000001174281,[(71401334787961,831647),(77131455754531,399643)]),
  (70000002195301,[(70481203816201,125777)]),
  (70000002705811,[]),
  (70000004747851,[]),
  (70000005318421,[(87823379687221,101234467)]),
  (70000005828931,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_R11 : List (ℕ × List (ℕ × ℕ)) := [
  (70000006339441,[]),
  (70000007870971,[]),
  (70000008891991,[(91983454205821,56312167)]),
  (70000009402501,[(92993143946881,827423),(93630161387941,2262973)]),
  (70000001744851,[]),
  (70000002765871,[]),
  (70000003276381,[]),
  (70000006879981,[(71180876239651,208409),(95618721411391,2382781)]),
  (70000007901001,[]),
  (70000008411511,[(77397787380091,893657)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_R12 : List (ℕ × List (ℕ × ℕ)) := [
  (70000000753861,[(75704272046581,1322369)]),
  (70000001264371,[]),
  (70000001774881,[]),
  (70000003306411,[]),
  (70000004327431,[(84703793497501,428083)]),
  (70000004837941,[(97952037996991,430921)]),
  (70000005888991,[(71343820340971,119891)]),
  (70000006399501,[]),
  (70000006910011,[(75277957427851,120943)]),
  (70000008441541,[(91364070350731,261577),(94826849981041,247087)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_R13 : List (ℕ × List (ℕ × ℕ)) := [
  (70000009462561,[]),
  (70000000273381,[(95935079893831,19999307)]),
  (70000002315421,[]),
  (70000003336441,[(77462556834841,4116643),(97141598296921,1457293)]),
  (70000003846951,[]),
  (70000005468571,[(79628548242421,267139)]),
  (70000005979081,[]),
  (70000008021121,[(78215887943371,1705051),(93801737822971,534211)]),
  (70000009042141,[(83034617358871,4227761)]),
  (70000009552651,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_R14 : List (ℕ × List (ℕ × ℕ)) := [
  (70000001895001,[]),
  (70000002405511,[(78911514995491,1035313),(93888292240921,1868519)]),
  (70000002916021,[(99397590575461,648391)]),
  (70000004447551,[(98795377153651,329009)]),
  (70000006071481,[(99237810737551,1502569)]),
  (70000007092501,[(71479258315951,1942727)]),
  (70000007603011,[(71591930425501,124739),(83331174241801,2100011),(95400275415931,1017857)]),
  (70000009645051,[(92924800173691,510751)]),
  (70000000966381,[(86223265974331,3878543)]),
  (70000001476891,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_R15 : List (ℕ × List (ℕ × ℕ)) := [
  (70000003518931,[]),
  (70000004029441,[]),
  (70000004539951,[(80563616829181,10945379)]),
  (70000005110521,[(83774884068361,4084427),(97725317715511,152441)]),
  (70000006642051,[(82761500787451,14329331)]),
  (70000007663071,[]),
  (70000008173581,[(93164381045221,2847379)]),
  (70000000515931,[]),
  (70000001536951,[]),
  (70000002047461,[(86130198529861,311981)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_R16 : List (ℕ × List (ℕ × ℕ)) := [
  (70000004089501,[(76073571679591,106963),(81010869084631,2366191),(89744673654121,10735297)]),
  (70000004600011,[(98541953505481,20431721)]),
  (70000005651061,[(91224285327661,1000537)]),
  (70000006672081,[(77267460605821,202183)]),
  (70000007182591,[]),
  (70000009224631,[(72744798401761,140123),(94109422892971,146009)]),
  (70000000035451,[]),
  (70000000545961,[(72437183454121,213557)]),
  (70000002077491,[]),
  (70000003098511,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_R17 : List (ℕ × List (ℕ × ℕ)) := [
  (70000003609021,[(92858419158991,1618307)]),
  (70000006221631,[(71915607699421,58816981)]),
  (70000007242651,[(86675966482591,549163)]),
  (70000007753161,[(76296212327821,6577579),(96336673938991,6036617)]),
  (70000000095511,[(85209346808071,10942031)]),
  (70000000606021,[(74687016909991,136559),(76774283501401,5855033),(82975925798251,145549)]),
  (70000001116531,[]),
  (70000002648061,[(80049405271321,5948791)]),
  (70000003669081,[(78390109423111,435427),(93909788017531,6895289)]),
  (70000004179591,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_R18 : List (ℕ × List (ℕ × ℕ)) := [
  (70000005230641,[(77052989318791,391873)]),
  (70000005741151,[(86179340853091,662999)]),
  (70000006251661,[]),
  (70000007783191,[]),
  (70000008804211,[(82054541043961,7929413)]),
  (70000009314721,[(94342031248951,13308481)]),
  (70000001657071,[]),
  (70000002678091,[]),
  (70000003188601,[(85992706565251,7622561)]),
  (70000006792201,[(76513532921311,130223)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_R19 : List (ℕ × List (ℕ × ℕ)) := [
  (70000007813221,[(81997457377321,221807)]),
  (70000008323731,[]),
  (70000000666081,[(71946757548151,207811)]),
  (70000001176591,[(71955856367881,136067)]),
  (70000001687101,[(71014996648081,271571),(85532571169531,828673)]),
  (70000003218631,[(70724715556981,106637),(85928223056161,121727)]),
  (70000004239651,[(80680614189661,2687653),(84975151937161,159209)]),
  (70000004750161,[(98365244703211,11170681)]),
  (70000006371781,[(91879170318421,11525071)]),
  (70000006882291,[(72544710854101,3378533)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_R20 : List (ℕ × List (ℕ × ℕ)) := [
  (70000007392801,[]),
  (70000008924331,[]),
  (70000000245661,[]),
  (70000000756171,[]),
  (70000002798211,[]),
  (70000003819231,[(87707505691291,7986959),(88151315007241,338263)]),
  (70000004329741,[]),
  (70000006942351,[]),
  (70000007452861,[(82017438378361,154643)]),
  (70000007963371,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_R21 : List (ℕ × List (ℕ × ℕ)) := [
  (70000009494901,[]),
  (70000000816231,[]),
  (70000001326741,[(74481655794031,2232761)]),
  (70000003368781,[(78206590988011,255511)]),
  (70000004389801,[(84808065227371,276553)]),
  (70000004900311,[(91980802198771,12731879)]),
  (70000005022741,[(96532915336651,165293)]),
  (70000006554271,[(72412591048591,387007),(74787220655941,16564321),(79655776357951,2079761)]),
  (70000007575291,[]),
  (70000008085801,[(90014610323431,166703)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_R22 : List (ℕ × List (ℕ × ℕ)) := [
  (70000000428151,[]),
  (70000001449171,[(72211705363591,108161),(72329721491821,125407)]),
  (70000001959681,[(75684204593791,3206537)]),
  (70000004001721,[]),
  (70000004512231,[(75348180785671,3387169),(90283317261931,12776471)]),
  (70000005082801,[(81851726504341,506903),(90867636857791,125453)]),
  (70000005593311,[(92180868697711,71285561),(94859670883771,970721)]),
  (70000007124841,[]),
  (70000008145861,[(91314931425511,7511599)]),
  (70000008656371,[(90680290919011,650821)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_R23 : List (ℕ × List (ℕ × ℕ)) := [
  (70000000998721,[(77120921715631,104327)]),
  (70000002019741,[]),
  (70000002530251,[(98500950846091,1827779)]),
  (70000004572291,[(98220534850231,254963)]),
  (70000006133851,[]),
  (70000007154871,[(87532507219951,117431)]),
  (70000007665381,[(76397787393721,148853),(89957478728911,3019957)]),
  (70000000007731,[(83547188442511,6872941),(89908274243581,176459),(93777558182101,408011)]),
  (70000000518241,[(94986954840571,137399)]),
  (70000001028751,[(81238634144461,528877)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_R24 : List (ℕ × List (ℕ × ℕ)) := [
  (70000002560281,[(82280430880441,213097)]),
  (70000003581301,[]),
  (70000004091811,[(80257552362781,10159913)]),
  (70000005142861,[(73516744148641,44357017)]),
  (70000005653371,[(87734492063011,232937)]),
  (70000006163881,[]),
  (70000007695411,[(71347459531141,160879),(97739229655861,605873)]),
  (70000008716431,[]),
  (70000009226941,[]),
  (70000001569291,[(82670192532721,1462427)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_R25 : List (ℕ × List (ℕ × ℕ)) := [
  (70000002590311,[(80151669045241,2974619)]),
  (70000003100821,[]),
  (70000005232951,[]),
  (70000007274991,[(85858214750101,1499521)]),
  (70000008296011,[]),
  (70000008806521,[]),
  (70000001148871,[(75961876808611,159207833)]),
  (70000001659381,[(87420673998451,109481)]),
  (70000002169891,[(79365722143501,7559051),(92817795418141,8240537)]),
  (70000003701421,[(83389048390441,10214587)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_R26 : List (ℕ × List (ℕ × ℕ)) := [
  (70000004722441,[]),
  (70000005293011,[]),
  (70000005803521,[]),
  (70000007845561,[(77957206735201,1901749),(91748895255811,136999)]),
  (70000008866581,[]),
  (70000009377091,[(85031143685281,4486373),(85847149505911,256057),(98377907425591,187181)]),
  (70000001719441,[(96505830498871,2460989)]),
  (70000002229951,[]),
  (70000002740461,[(76114289629171,1187227)]),
  (70000004271991,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_R27 : List (ℕ × List (ℕ × ℕ)) := [
  (70000005443161,[(79281076222141,4590959)]),
  (70000005953671,[(72128622323551,121553),(79530397564411,115849),(97539006913141,6893203)]),
  (70000007995711,[(90028762081051,468239)]),
  (70000008506221,[(99194474957371,387509)]),
  (70000009016731,[]),
  (70000000848571,[(93236403618151,102559)]),
  (70000001869591,[]),
  (70000002380101,[]),
  (70000004422141,[(82209722002201,6294293)]),
  (70000006013731,[(94940392124371,983527)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_R28 : List (ℕ × List (ℕ × ℕ)) := [
  (70000006524241,[]),
  (70000008566281,[(89361841066291,368939)]),
  (70000009076791,[]),
  (70000009587301,[(96672071653951,489613)]),
  (70000001419141,[]),
  (70000002440161,[(98303620262641,4591511)]),
  (70000002950671,[]),
  (70000004992711,[(93777805659331,13721671)]),
  (70000005031981,[]),
  (70000007074021,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_R29 : List (ℕ × List (ℕ × ℕ)) := [
  (70000007584531,[]),
  (70000008095041,[(90265861402741,252163)]),
  (70000009626571,[]),
  (70000000947901,[(78973795247371,1947091)]),
  (70000001458411,[]),
  (70000003500451,[(97884730510591,480329)]),
  (70000004521471,[(79462954187641,12469799),(88007430508021,902597)]),
  (70000005062011,[]),
  (70000006083031,[]),
  (70000006593541,[(85531421812861,247813),(99532953426931,335579)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_R30 : List (ℕ × List (ℕ × ℕ)) := [
  (70000008635581,[(74568552925891,424661)]),
  (70000009656601,[(79298665973551,288583)]),
  (70000000467421,[]),
  (70000002509461,[(86755683501511,9573583)]),
  (70000003019971,[]),
  (70000003530481,[(94953290228821,596851)]),
  (70000005632581,[(76682713754671,3032441)]),
  (70000006653601,[]),
  (70000007164111,[]),
  (70000009206151,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_R31 : List (ℕ × List (ℕ × ℕ)) := [
  (70000000527481,[]),
  (70000001037991,[(77995911390421,2050231),(98332291144111,238531)]),
  (70000003080031,[]),
  (70000003590541,[]),
  (70000004101051,[(89970346653211,397217)]),
  (70000005662611,[]),
  (70000006173121,[]),
  (70000008215161,[]),
  (70000008725671,[]),
  (70000009236181,[(93378376668601,9220621)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_R32 : List (ℕ × List (ℕ × ℕ)) := [
  (70000001068021,[]),
  (70000002089041,[]),
  (70000002599551,[(90026845845961,987797),(96400696439071,11318873)]),
  (70000004641591,[(80987153894671,17425279)]),
  (70000006203151,[(97246066824931,455123)]),
  (70000007224171,[(72445832556121,8249723),(80971316883481,457469)]),
  (70000007734681,[]),
  (70000000077031,[(72286925087401,3534347)]),
  (70000001098051,[(76291336428331,1114693),(85426785761341,222193)]),
  (70000001608561,[(97041835257391,13974403)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_R33 : List (ℕ × List (ℕ × ℕ)) := [
  (70000003650601,[]),
  (70000004161111,[]),
  (70000004671621,[(86142975645751,743123)]),
  (70000005782731,[(85092364534201,696361),(97484174394631,174599)]),
  (70000006803751,[]),
  (70000007314261,[]),
  (70000009356301,[]),
  (70000000167121,[(86405551449241,921197)]),
  (70000000677631,[(92105865778951,129169)]),
  (70000002209161,[(76447715941621,15922177)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_R34 : List (ℕ × List (ℕ × ℕ)) := [
  (70000003230181,[]),
  (70000003740691,[(87236343171001,5734171)]),
  (70000006353301,[]),
  (70000007374321,[]),
  (70000007884831,[]),
  (70000000227181,[]),
  (70000000737691,[(85329516909661,207239),(93326717320861,1735913)]),
  (70000001248201,[]),
  (70000002779731,[]),
  (70000003800751,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_R35 : List (ℕ × List (ℕ × ℕ)) := [
  (70000004311261,[]),
  (70000006503451,[]),
  (70000007013961,[]),
  (70000007524471,[]),
  (70000009056001,[(84203381519281,414389)]),
  (70000000377331,[]),
  (70000000887841,[(97002647789071,4961317)]),
  (70000002929881,[]),
  (70000003950901,[]),
  (70000004461411,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_R36 : List (ℕ × List (ℕ × ℕ)) := [
  (70000005528841,[]),
  (70000006549861,[(94304645878831,699373)]),
  (70000007060371,[]),
  (70000009102411,[(79633295024671,459509)]),
  (70000000423741,[(92041265589661,429503),(98756758663951,5330161)]),
  (70000000934251,[]),
  (70000002976291,[(75054472636531,10972711),(91264400570731,9600293),(95072343669691,8491127)]),
  (70000003486801,[(80639224859581,12321541)]),
  (70000003997311,[(84017093914141,204233),(85370404362631,8252059)]),
  (70000006099411,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_R37 : List (ℕ × List (ℕ × ℕ)) := [
  (70000007120431,[(72327583531591,558241)]),
  (70000007630941,[]),
  (70000009672981,[(98287846099831,1967387)]),
  (70000000994311,[]),
  (70000001504821,[(85258913633281,205253)]),
  (70000003546861,[(86483501537821,2631689)]),
  (70000004057371,[(81423173775331,994837)]),
  (70000004567881,[]),
  (70000005108421,[(75786791663971,1831273),(97248189962311,2173711)]),
  (70000006129441,[(92032017791101,335021)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_R38 : List (ℕ × List (ℕ × ℕ)) := [
  (70000006639951,[]),
  (70000008681991,[(73528426114531,270763),(95199386215321,626921)]),
  (70000009192501,[]),
  (70000000003321,[(78594817714801,280069)]),
  (70000001534851,[]),
  (70000002555871,[(85251193731091,600659),(92078970416821,102607)]),
  (70000003066381,[(72644943634651,990917)]),
  (70000005678991,[]),
  (70000006700011,[(87183308225401,12478339)]),
  (70000007210521,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_R39 : List (ℕ × List (ℕ × ℕ)) := [
  (70000009252561,[(87743894661811,7983511),(98459772684661,112771)]),
  (70000000063381,[]),
  (70000000573891,[(80071615487251,129841)]),
  (70000002105421,[(83115486437371,637423)]),
  (70000003126441,[(94567203364021,2381317)]),
  (70000003636951,[]),
  (70000005198511,[(87003629666341,23481119)]),
  (70000005709021,[]),
  (70000007240551,[]),
  (70000008261571,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_R40 : List (ℕ × List (ℕ × ℕ)) := [
  (70000008772081,[(98401467367591,381487)]),
  (70000001114431,[(79599386620141,5672663),(81104477817751,440329)]),
  (70000002135451,[(72314348169451,66019103),(96013057563811,108727)]),
  (70000002645961,[(97131209238451,146021)]),
  (70000004688001,[(89765353991701,15434273)]),
  (70000006249561,[(79539835658671,7519789)]),
  (70000007270581,[(95891321889751,126011)]),
  (70000007781091,[(91203248830081,16010831)]),
  (70000000123441,[]),
  (70000000633951,[(85543569564841,1005527)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_R41 : List (ℕ × List (ℕ × ℕ)) := [
  (70000001144461,[]),
  (70000002675991,[]),
  (70000003697011,[(75246507819871,19787549)]),
  (70000004207521,[]),
  (70000005829141,[]),
  (70000006339651,[]),
  (70000006850161,[(74760100618591,377459),(75519945234121,2326327),(81454506566821,2952143)]),
  (70000008381691,[(70950461605411,108761)]),
  (70000009402711,[(98511520680961,313711)]),
  (70000000213531,[(72413059992661,1156633),(84568789098181,9632267)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_R42 : List (ℕ × List (ℕ × ℕ)) := [
  (70000002255571,[]),
  (70000003276591,[]),
  (70000003787101,[(89544481449811,11873921)]),
  (70000006399711,[]),
  (70000006910221,[]),
  (70000007420731,[(74662706601871,107339)]),
  (70000008952261,[(95778176687581,398549)]),
  (70000000273591,[]),
  (70000000784101,[(84381275261671,7944047)]),
  (70000002826141,[(79560007590451,217499),(97049858118601,4658911)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_R43 : List (ℕ × List (ℕ × ℕ)) := [
  (70000003847161,[]),
  (70000004357671,[]),
  (70000005032191,[(79823181785581,172883)]),
  (70000005542701,[(77798216813551,181501)]),
  (70000007584741,[(98181118322521,317321)]),
  (70000008095251,[(73975435741441,3635831)]),
  (70000008605761,[(79558063732381,5191799)]),
  (70000000437601,[(76786679536801,23738453),(94587152937511,132949)]),
  (70000001458621,[(95384410278391,7934807)]),
  (70000001969131,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_R44 : List (ℕ × List (ℕ × ℕ)) := [
  (70000004011171,[(76527662588611,49666957)]),
  (70000006143301,[(77040031445611,7398883)]),
  (70000007164321,[]),
  (70000007674831,[(77992785027391,11964959)]),
  (70000000017181,[]),
  (70000001038201,[]),
  (70000001548711,[]),
  (70000003590751,[(82815107922781,1857899)]),
  (70000004101261,[]),
  (70000004611771,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_R45 : List (ℕ × List (ℕ × ℕ)) := [
  (70000005182341,[]),
  (70000006713871,[(70214020674031,286163),(92971307256061,114901)]),
  (70000007734891,[(77118930315661,566179)]),
  (70000008245401,[]),
  (70000000587751,[]),
  (70000001608771,[]),
  (70000002119281,[]),
  (70000004161321,[(76867937563651,103069)]),
  (70000004671831,[(81411107975431,394699)]),
  (70000006864021,[(75577871796661,395677),(79076569379041,130589)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_R46 : List (ℕ × List (ℕ × ℕ)) := [
  (70000007885041,[]),
  (70000008395551,[(71238047728081,1066267),(79353254567821,177113)]),
  (70000000737901,[]),
  (70000001248411,[(97343504955931,830861)]),
  (70000001758921,[]),
  (70000003290451,[]),
  (70000004311471,[(74492648527531,4061609)]),
  (70000004821981,[(75265811327941,124991)]),
  (70000005392551,[(72698206958611,953501),(95096333419321,8350889)]),
  (70000007434591,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_R47 : List (ℕ × List (ℕ × ℕ)) := [
  (70000008455611,[]),
  (70000008966121,[]),
  (70000001308471,[(80129921058421,1403939)]),
  (70000001818981,[]),
  (70000002329491,[]),
  (70000003861021,[]),
  (70000004882041,[(95898138383281,138563)]),
  (70000006443601,[(76412481202291,299029),(84464678855791,648997)]),
  (70000006954111,[(84196560535321,3104483)]),
  (70000007464621,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_R48 : List (ℕ × List (ℕ × ℕ)) := [
  (70000008996151,[(82440569498521,217111)]),
  (70000000317481,[]),
  (70000000827991,[(96562873484311,211801)]),
  (70000002870031,[(83037142805851,170741)]),
  (70000003891051,[(75222540079921,1104307)]),
  (70000004401561,[]),
  (70000007014171,[]),
  (70000007524681,[(73108350782701,144413)]),
  (70000008035191,[]),
  (70000009566721,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_R49 : List (ℕ × List (ℕ × ℕ)) := [
  (70000000888051,[]),
  (70000001398561,[]),
  (70000003440601,[]),
  (70000004461621,[(78072202875901,13192507)]),
  (70000004972131,[(80858012552551,3057983),(86790207160891,125471)]),
  (70000006023181,[(80165213245351,161561)]),
  (70000006533691,[]),
  (70000008575731,[(92532999526201,507667)]),
  (70000009596751,[(90984619633141,397951)]),
  (70000000407571,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_R50 : List (ℕ × List (ℕ × ℕ)) := [
  (70000002449611,[]),
  (70000002960121,[(84571333163551,513841),(85863739258531,1864217)]),
  (70000003470631,[]),
  (70000005002161,[]),
  (70000005064531,[(88309363001401,942521)]),
  (70000006085551,[(95132475157261,158941),(95628255412231,207539393)]),
  (70000006596061,[(77866658879551,11317307),(96355286487001,279173)]),
  (70000008638101,[]),
  (70000009148611,[(81611255855671,839413),(93166729345231,1157059),(95907716243881,867011)]),
  (70000009659121,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_R51 : List (ℕ × List (ℕ × ℕ)) := [
  (70000001490961,[]),
  (70000002511981,[(95641627711171,648649)]),
  (70000003022491,[]),
  (70000005214681,[]),
  (70000005725191,[]),
  (70000006235701,[]),
  (70000007767231,[(79601789096371,2643757)]),
  (70000008788251,[(94132226427781,247607)]),
  (70000009298761,[]),
  (70000001641111,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_R52 : List (ℕ × List (ℕ × ℕ)) := [
  (70000002662131,[]),
  (70000003172641,[]),
  (70000005785251,[(86591519524051,2487073)]),
  (70000006295761,[]),
  (70000006806271,[]),
  (70000008337801,[]),
  (70000009358821,[]),
  (70000000169641,[(86488377104671,8064809)]),
  (70000002211681,[]),
  (70000003232701,[(79877886237691,462739)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_R53 : List (ℕ × List (ℕ × ℕ)) := [
  (70000003743211,[]),
  (70000005304771,[]),
  (70000007346811,[(89167370762011,2073997)]),
  (70000008367831,[]),
  (70000008878341,[]),
  (70000001220691,[]),
  (70000001731201,[]),
  (70000002241711,[]),
  (70000003773241,[]),
  (70000004794261,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_R54 : List (ℕ × List (ℕ × ℕ)) := [
  (70000005364831,[]),
  (70000005875341,[(89951967514951,2223211)]),
  (70000007917381,[]),
  (70000008938401,[]),
  (70000009448911,[(81340760900941,266777453)]),
  (70000001791261,[(71656311155971,472883),(85050583977901,300239)]),
  (70000002301771,[(82734036624781,115249)]),
  (70000002812281,[]),
  (70000004343811,[]),
  (70000006926391,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_R55 : List (ℕ × List (ℕ × ℕ)) := [
  (70000007436901,[]),
  (70000007947411,[]),
  (70000009478941,[(79046910341941,8315731)]),
  (70000000800271,[(80365846110091,191531)]),
  (70000001310781,[]),
  (70000003352821,[]),
  (70000004373841,[]),
  (70000004884351,[]),
  (70000005935401,[]),
  (70000006445911,[(90365145780451,770611)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_R56 : List (ℕ × List (ℕ × ℕ)) := [
  (70000008487951,[]),
  (70000009508971,[(87637033433491,2795437),(99249395604901,5410759)]),
  (70000000319791,[]),
  (70000002361831,[]),
  (70000002872341,[]),
  (70000003382851,[(78200887584361,932221)]),
  (70000004914381,[(77246332923301,2365681),(89065346990161,231419)]),
  (70000005514981,[(70532857985131,7432487),(98722465651351,148157)]),
  (70000006025491,[]),
  (70000008067531,[(74002119560911,2938219)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_R57 : List (ℕ × List (ℕ × ℕ)) := [
  (70000008578041,[]),
  (70000009088551,[]),
  (70000000920391,[(80301828276211,6919247)]),
  (70000001941411,[]),
  (70000002451921,[(72612109569541,1911529)]),
  (70000004493961,[]),
  (70000006117891,[]),
  (70000007138911,[(71589301345411,1058773)]),
  (70000007649421,[(97704048834241,105907)]),
  (70000009691461,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_R58 : List (ℕ × List (ℕ × ℕ)) := [
  (70000000502281,[(87601581759541,513017)]),
  (70000001012791,[(71883942702421,193619)]),
  (70000002544321,[(83708050638061,2513057)]),
  (70000003565341,[(98510282982961,210809)]),
  (70000004075851,[(81025244011561,111323),(82321820973241,1082629),(95776445266351,367001)]),
  (70000006688461,[(86388622311841,922391),(87435451655401,2888891)]),
  (70000007709481,[]),
  (70000008219991,[(84304684245631,206467)]),
  (70000000562341,[(70840536898981,51660431)]),
  (70000001072851,[(96242560866301,5734121)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_R59 : List (ℕ × List (ℕ × ℕ)) := [
  (70000001583361,[(86583425780701,1926367)]),
  (70000003114891,[(74021746780831,35870971)]),
  (70000004135911,[(83210933417461,674857)]),
  (70000004646421,[(83859590997031,3996413)]),
  (70000005697471,[]),
  (70000006207981,[(89960280481921,761003)]),
  (70000006718491,[(99117535228561,230309)]),
  (70000008250021,[(98093356192681,208213)]),
  (70000009271041,[]),
  (70000000081861,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_R60 : List (ℕ × List (ℕ × ℕ)) := [
  (70000002123901,[]),
  (70000003144921,[]),
  (70000003655431,[(98044659154291,3902929),(98557607860561,317431)]),
  (70000006268041,[(86680019978401,19612589)]),
  (70000006778551,[]),
  (70000007289061,[]),
  (70000008820591,[(72126578555881,134087),(94734509311291,585023)]),
  (70000000141921,[(90469420843651,4342879)]),
  (70000000652431,[(78276804327571,532267),(92178089645491,3742493)]),
  (70000002694471,[(93486123983101,389357)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_R61 : List (ℕ × List (ℕ × ℕ)) := [
  (70000003715491,[(85139716353541,1768541)]),
  (70000004226001,[]),
  (70000005277051,[(71404442791531,122149)]),
  (70000005787561,[]),
  (70000007829601,[]),
  (70000008850621,[]),
  (70000009361131,[(91906293641011,2423359)]),
  (70000001703481,[(96502988473741,650213)]),
  (70000002213991,[(93331617140611,32249461)]),
  (70000002724501,[(77024081736451,1462613)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_R62 : List (ℕ × List (ℕ × ℕ)) := [
  (70000004256031,[]),
  (70000006838611,[]),
  (70000007349121,[]),
  (70000007859631,[(73219742357611,8708657),(96227164545361,7276429)]),
  (70000009391161,[(89709459381391,748633)]),
  (70000000712491,[]),
  (70000001223001,[(72151731954151,172157),(75864909081811,3802529)]),
  (70000003265041,[]),
  (70000004286061,[(96875924737441,2288833)]),
  (70000004796571,[(83209275431131,2856923),(84700428174211,7250263),(91622815636201,281783)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_R63 : List (ℕ × List (ℕ × ℕ)) := [
  (70000005397171,[]),
  (70000006418191,[]),
  (70000006928701,[]),
  (70000008970741,[(72737552479441,1621031)]),
  (70000000292071,[]),
  (70000000802581,[(79316601546031,626333),(91750837850521,319357)]),
  (70000002844621,[]),
  (70000003355131,[]),
  (70000003865641,[(87755577401341,108739),(93301171465351,2079863)]),
  (70000005967741,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_R64 : List (ℕ × List (ℕ × ℕ)) := [
  (70000006988761,[(70196047423351,787043),(84096741060181,1396979)]),
  (70000007499271,[]),
  (70000009541311,[(78513893039431,2116523)]),
  (70000000862641,[]),
  (70000001373151,[]),
  (70000003415191,[]),
  (70000003925701,[(99659871202741,376801)]),
  (70000004436211,[]),
  (70000005039121,[(97636778873791,36747043),(99779256100681,1576879)]),
  (70000005549631,[(73411813308991,168013)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_R65 : List (ℕ × List (ℕ × ℕ)) := [
  (70000006060141,[]),
  (70000007591671,[(83956202854681,492587)]),
  (70000008612691,[]),
  (70000009123201,[(85864104310141,5366089),(93921355502131,129499)]),
  (70000001465551,[(88847740695871,6622373)]),
  (70000002486571,[]),
  (70000002997081,[]),
  (70000006600681,[(75635555589751,1227547)]),
  (70000007621701,[]),
  (70000008132211,[(94376396068111,7064549),(98093928356581,1677593)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_R66 : List (ℕ × List (ℕ × ℕ)) := [
  (70000000474561,[]),
  (70000000985071,[(87430499110111,282101)]),
  (70000001495581,[(82342226540731,12263791)]),
  (70000003027111,[]),
  (70000004048131,[(72925799140351,1328449),(88605765112021,2569823),(99304658977681,135597647),(99317666261971,29922337)]),
  (70000004558641,[(73399619807671,451681)]),
  (70000005129211,[(76346492896831,9239623)]),
  (70000007171251,[(75149892682021,1341203)]),
  (70000008192271,[(99842278139761,208721)]),
  (70000008702781,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_R67 : List (ℕ × List (ℕ × ℕ)) := [
  (70000001045131,[]),
  (70000001555641,[(72926068239181,3592217)]),
  (70000002066151,[(96835232317981,10184557),(98058828812101,59429339)]),
  (70000003597681,[]),
  (70000004618701,[(92091950664871,5370557)]),
  (70000006180261,[]),
  (70000006690771,[]),
  (70000007201281,[]),
  (70000008732811,[]),
  (70000000054141,[(80068947552751,7342051),(80124158188231,3886079)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_R68 : List (ℕ × List (ℕ × ℕ)) := [
  (70000000564651,[(70486818306061,182297)]),
  (70000002606691,[(92031917271451,7984127)]),
  (70000003627711,[]),
  (70000004138221,[]),
  (70000005189271,[(97893849908011,20973731)]),
  (70000005699781,[]),
  (70000007741821,[(74152154040121,1667077),(98814256044661,3724213)]),
  (70000008762841,[]),
  (70000009273351,[]),
  (70000001615701,[(71728457274631,5666519)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_R69 : List (ℕ × List (ℕ × ℕ)) := [
  (70000002126211,[]),
  (70000002636721,[(97360723293991,28204361)]),
  (70000004168251,[(96598794776641,346217)]),
  (70000005279361,[(95745232867441,131477)]),
  (70000007321401,[]),
  (70000007831911,[]),
  (70000008342421,[(90940038603571,831541),(92555240682061,168617)]),
  (70000000174261,[(96736516680961,100449121)]),
  (70000001195281,[(75914270776501,281363),(79314914192671,595057),(82231785570091,115361)]),
  (70000001705791,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_R70 : List (ℕ × List (ℕ × ℕ)) := [
  (70000003747831,[]),
  (70000004768851,[(88055269626481,5237273)]),
  (70000005339421,[(84575845898701,209201)]),
  (70000005849931,[(77934148576441,700759)]),
  (70000007891971,[]),
  (70000008402481,[(77264426333251,117764243),(94190152590691,8634139)]),
  (70000008912991,[(79873236066781,114679)]),
  (70000000744831,[(71670743248261,165931),(98239396919821,2557507)]),
  (70000001765851,[]),
  (70000002276361,[(73370440857871,540167)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_R71 : List (ℕ × List (ℕ × ℕ)) := [
  (70000004318401,[(93324810062641,11756341)]),
  (70000005489571,[]),
  (70000007021101,[]),
  (70000008042121,[(92730785371381,294821)]),
  (70000008552631,[(71142593235871,761879)]),
  (70000000894981,[(99601854326131,267797)]),
  (70000001916001,[(76664717113141,104053)]),
  (70000002426511,[(79235659256911,120413)]),
  (70000004468551,[]),
  (70000004979061,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_R72 : List (ℕ × List (ℕ × ℕ)) := [
  (70000005075157,[(70101861519847,242453)]),
  (70000005585667,[(77705429621977,806639)]),
  (70000007627707,[(77895186699487,317171),(86409671578387,11380387)]),
  (70000008648727,[(79530768847687,884813),(91281516496327,386143)]),
  (70000009159237,[(75967112951887,4097101)]),
  (70000001501587,[(89191012761007,1901461),(94860500965387,276763)]),
  (70000002012097,[]),
  (70000002522607,[]),
  (70000004054137,[]),
  (70000005645727,[(82989064218217,3031163)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_R73 : List (ℕ × List (ℕ × ℕ)) := [
  (70000006156237,[(95066866524787,722977)]),
  (70000008198277,[]),
  (70000009219297,[]),
  (70000000030117,[(70465041967477,3886187)]),
  (70000002072157,[(95052400202917,146521)]),
  (70000002582667,[]),
  (70000003093177,[(72695061959677,259157)]),
  (70000004624707,[]),
  (70000005795877,[]),
  (70000006306387,[(83967802398637,294251),(93108693257737,534431)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_R74 : List (ℕ × List (ℕ × ℕ)) := [
  (70000008348427,[(82672255646137,207139),(89242156373527,13930649),(91873478577037,1456739)]),
  (70000008858937,[(82017759874207,13132351)]),
  (70000009369447,[(83061825316627,1513651),(90237267991027,14427733),(94981919852977,6175333)]),
  (70000001201287,[(94180523297017,12607877)]),
  (70000002222307,[(72691423705057,24841277)]),
  (70000002732817,[(74675699498557,723133),(94376962950427,332779),(99533803138927,52298459)]),
  (70000004774857,[]),
  (70000005345427,[(86120162648677,7432127)]),
  (70000006366447,[(94576081820377,19260853)]),
  (70000006876957,[(80034442878547,229963),(93956146043917,156109),(95384066507887,4069027)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_R75 : List (ℕ × List (ℕ × ℕ)) := [
  (70000008918997,[]),
  (70000009429507,[]),
  (70000000240327,[(86458366334497,4972469),(89473233679987,7622257),(98155707489997,18397271),(99541414903087,258703)]),
  (70000001771857,[(85534850681437,140761)]),
  (70000002792877,[(70277384827807,2769073)]),
  (70000003303387,[(71198603696377,189473),(75205797827317,685963)]),
  (70000005375457,[]),
  (70000006906987,[]),
  (70000007928007,[]),
  (70000008438517,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_R76 : List (ℕ × List (ℕ × ℕ)) := [
  (70000000780867,[(80900551201627,275453),(88229772761287,1129717),(90690593813977,6553061),(93698380385767,646781)]),
  (70000001801887,[(85574978328997,679157)]),
  (70000002312397,[]),
  (70000004354437,[(92794324352887,22028191)]),
  (70000004864947,[]),
  (70000005435517,[(73007927802967,358223)]),
  (70000005946027,[(73108640194747,6133199)]),
  (70000007477557,[(79363632318127,324151)]),
  (70000008498577,[(88099455444157,3206773)]),
  (70000009009087,[(80900966816827,174761),(85296507436297,60592661)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_R77 : List (ℕ × List (ℕ × ℕ)) := [
  (70000001351437,[]),
  (70000002372457,[(94636400198497,6504191)]),
  (70000002882967,[(79666956429217,148711),(85274056227517,2150353)]),
  (70000004925007,[(82574760638527,113501)]),
  (70000006486567,[]),
  (70000007507587,[(93487224861187,101414471)]),
  (70000008018097,[(87778492221577,31999577)]),
  (70000000360447,[]),
  (70000000870957,[(79469323233457,10540273),(80586892416187,2508113)]),
  (70000001381467,[(73301028981337,44813473),(81935576623057,193201),(89131417745527,2325173)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_R78 : List (ℕ × List (ℕ × ℕ)) := [
  (70000002912997,[]),
  (70000003934017,[(79935250905667,4064149)]),
  (70000004444527,[]),
  (70000005495577,[]),
  (70000006006087,[]),
  (70000006516597,[(89289178638817,1961419)]),
  (70000008048127,[(96002219223067,2364367)]),
  (70000009069147,[]),
  (70000009579657,[]),
  (70000001922007,[(82724792440447,760621)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_R79 : List (ℕ × List (ℕ × ℕ)) := [
  (70000002943027,[(78890379908497,9421609)]),
  (70000003453537,[(86515937207857,211943)]),
  (70000005024337,[]),
  (70000006555867,[(83966415592447,12688649)]),
  (70000007576887,[]),
  (70000008087397,[]),
  (70000000429747,[(82316501897017,24254897),(97463014017757,1075897)]),
  (70000001450767,[]),
  (70000001961277,[(76139731136857,1801897)]),
  (70000004003317,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_R80 : List (ℕ × List (ℕ × ℕ)) := [
  (70000004513827,[(89931577405057,549089)]),
  (70000006135447,[(79087878489007,225961),(94206765892627,2602319)]),
  (70000007156467,[(71861397066847,3470417),(99762652348747,361871)]),
  (70000007666977,[]),
  (70000000009327,[(93639609192517,177586967)]),
  (70000000519837,[]),
  (70000001030347,[(75387606543637,401887),(78931844170567,6960433),(82396175751277,111829),(85856530459087,318313)]),
  (70000002561877,[(92595760206337,495371)]),
  (70000003582897,[]),
  (70000004093407,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_R81 : List (ℕ × List (ℕ × ℕ)) := [
  (70000006706017,[]),
  (70000007727037,[]),
  (70000008237547,[]),
  (70000000579897,[]),
  (70000001090407,[(94063913512957,1896199)]),
  (70000001600917,[]),
  (70000003132447,[(99322747983847,102345073)]),
  (70000004153467,[(72909775357807,2008621)]),
  (70000004663977,[]),
  (70000006856167,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_R82 : List (ℕ × List (ℕ × ℕ)) := [
  (70000007366677,[(83818098443467,110251)]),
  (70000007877187,[(85903464406147,1030369)]),
  (70000009408717,[(85367354371687,106319)]),
  (70000000730047,[(89522780186227,135799)]),
  (70000001240557,[(72438881594467,944417),(95763231453277,936181)]),
  (70000003282597,[]),
  (70000004303617,[(76404263424877,715877)]),
  (70000004814127,[(79391254371817,529183)]),
  (70000005384697,[(81101290890007,2880827),(89638182052807,7598599),(93513353703157,487637),(98801964180307,943403)]),
  (70000007426737,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_R83 : List (ℕ × List (ℕ × ℕ)) := [
  (70000007937247,[(77879124322387,1689053),(78177380090197,9565463)]),
  (70000008447757,[(91675304309977,2003971)]),
  (70000000279597,[(80411919116917,145441)]),
  (70000001300617,[(70890966325567,255181),(98742113008927,4923509)]),
  (70000001811127,[(87164582934817,682751)]),
  (70000003853167,[]),
  (70000004874187,[]),
  (70000005414727,[(70516746699787,364411),(75497401719127,7832381),(93960412445287,1503287)]),
  (70000006435747,[(87416275115557,315467),(96340106311837,30948361)]),
  (70000006946257,[(94276303781047,5501879),(98575768971067,109741)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_R84 : List (ℕ × List (ℕ × ℕ)) := [
  (70000008988297,[]),
  (70000000309627,[(77453591294467,1125811)]),
  (70000000820137,[]),
  (70000002862177,[]),
  (70000003372687,[(82654791228397,252667)]),
  (70000003883197,[(92065547373187,601819),(95725327707397,363691)]),
  (70000005985297,[(96629932598587,734813)]),
  (70000007006317,[]),
  (70000007516827,[(91996634709367,7940047)]),
  (70000009558867,[(76150059204607,22822991)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_R85 : List (ℕ × List (ℕ × ℕ)) := [
  (70000000880197,[]),
  (70000001390707,[(94733163324187,107761)]),
  (70000003432747,[]),
  (70000003943257,[(95745852311497,8037229),(99050265103177,758521)]),
  (70000004453767,[(96241885268917,250279)]),
  (70000006015327,[]),
  (70000006525837,[]),
  (70000008567877,[(80733510927457,3754687)]),
  (70000009078387,[]),
  (70000009588897,[(72743440809427,15914399),(99863405461207,717413)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_R86 : List (ℕ × List (ℕ × ℕ)) := [
  (70000001420737,[]),
  (70000002441757,[]),
  (70000002952267,[(90135094739077,448073)]),
  (70000004994307,[(98023524868657,694747)]),
  (70000005128287,[(79433176746157,44641199)]),
  (70000005638797,[(86725898882857,3899299)]),
  (70000007170327,[(70508959604317,596671)]),
  (70000008191347,[(90522912983737,888469)]),
  (70000008701857,[(76066670112667,25140737)]),
  (70000001044207,[(78738412966447,3590603),(79595661868957,2674271),(80115012370627,413737)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_R87 : List (ℕ × List (ℕ × ℕ)) := [
  (70000002065227,[(83741387993497,211543)]),
  (70000002575737,[]),
  (70000004617777,[]),
  (70000005188347,[(96950409559237,158243)]),
  (70000005698857,[(92558303140537,9722833)]),
  (70000006209367,[]),
  (70000007740897,[(85061793069487,683437)]),
  (70000008761917,[]),
  (70000009272427,[]),
  (70000001614777,[(89555081038657,846943187)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_R88 : List (ℕ × List (ℕ × ℕ)) := [
  (70000002635797,[]),
  (70000003146307,[]),
  (70000006749907,[]),
  (70000007770927,[(78625942087927,101279)]),
  (70000008281437,[(97391253863137,70318789)]),
  (70000000623787,[]),
  (70000001134297,[(86221365003007,6060371)]),
  (70000001644807,[(86599343033437,589643),(96565318623007,959597)]),
  (70000003176337,[(93625625406547,108801409)]),
  (70000004197357,[(95119514483227,1110583)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_R89 : List (ℕ × List (ℕ × ℕ)) := [
  (70000004707867,[]),
  (70000005278437,[]),
  (70000007320477,[(80432237308657,251219),(89291390972017,1549817),(95801134222027,259159)]),
  (70000008341497,[(93775985466397,714481)]),
  (70000008852007,[(96210782761327,157679)]),
  (70000001194357,[]),
  (70000001704867,[]),
  (70000002215377,[(72935972282407,899309),(86276809512127,245407)]),
  (70000003746907,[]),
  (70000004767927,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_R90 : List (ℕ × List (ℕ × ℕ)) := [
  (70000006329487,[]),
  (70000006839997,[]),
  (70000007350507,[]),
  (70000008882037,[(80923654264687,9094409),(88345139275627,8672297)]),
  (70000000203367,[(71653700351467,1814167),(87822210609367,289607)]),
  (70000000713877,[(72687571419697,621289)]),
  (70000002755917,[(80215037285617,161233)]),
  (70000003776937,[]),
  (70000004287447,[]),
  (70000005338497,[(94348205975257,100649),(97505173779247,405037)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_R91 : List (ℕ × List (ℕ × ℕ)) := [
  (70000005849007,[]),
  (70000007891047,[]),
  (70000008912067,[]),
  (70000009422577,[(73133853165607,13283423)]),
  (70000001764927,[]),
  (70000002275437,[(79503836134957,1685153),(81882656008387,7733567)]),
  (70000002785947,[]),
  (70000004317477,[(85133577051757,448421),(85236917549017,117765371)]),
  (70000005428587,[(94044217780747,2343349)]),
  (70000007470627,[(99599901564397,1419679)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_R92 : List (ℕ × List (ℕ × ℕ)) := [
  (70000007981137,[(79271320871977,325883)]),
  (70000008491647,[(88146634729387,890317)]),
  (70000000323487,[(83141392527427,247183),(97258418350327,8271983)]),
  (70000001344507,[(86408588629597,182159)]),
  (70000001855017,[]),
  (70000003897057,[(89074473381127,116549)]),
  (70000004918077,[(70410835288027,112939),(89145340337287,646643),(90931722544897,1488761)]),
  (70000005488647,[]),
  (70000005999157,[(90598403478817,2449519)]),
  (70000008041197,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_R93 : List (ℕ × List (ℕ × ℕ)) := [
  (70000008551707,[(98289086538877,425801)]),
  (70000009062217,[(78589782934897,3279187)]),
  (70000000894057,[(82589286743197,104033)]),
  (70000001915077,[]),
  (70000002425587,[(94864983146167,2199683)]),
  (70000004467627,[(71010731565007,4783567),(99483628377367,5920303)]),
  (70000006091557,[]),
  (70000007112577,[(76792302332287,3416059),(83916656739457,3037147)]),
  (70000007623087,[(89825271911917,463399)]),
  (70000009665127,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_R94 : List (ℕ × List (ℕ × ℕ)) := [
  (70000000475947,[]),
  (70000000986457,[(85934554721557,7593983),(91395034005817,122453)]),
  (70000002517987,[(70915672653367,5312641)]),
  (70000003539007,[]),
  (70000004049517,[]),
  (70000005100567,[(82058504513527,255259),(94531491079567,573973)]),
  (70000005611077,[]),
  (70000006121587,[(98863519149937,2540563)]),
  (70000007653117,[]),
  (70000008674137,[(97345549316557,2307959)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_R95 : List (ℕ × List (ℕ × ℕ)) := [
  (70000009184647,[(84282696013057,34551893),(95237390103397,140297)]),
  (70000001526997,[]),
  (70000002548017,[]),
  (70000003058527,[]),
  (70000005671137,[(70926927446917,1386991),(92415232685317,2021807)]),
  (70000006181647,[(71674347270067,216571)]),
  (70000006692157,[(75202813711567,703117),(94099061091577,1112143)]),
  (70000008223687,[(71634396288997,12093371),(83109245955277,13781563)]),
  (70000009244707,[(74743962728977,116533),(81210639355387,615539)]),
  (70000000055527,[(78252137418997,109097)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_R96 : List (ℕ × List (ℕ × ℕ)) := [
  (70000002097567,[(85099199130487,112349)]),
  (70000003118587,[(91719597465037,13411901)]),
  (70000003629097,[]),
  (70000005190657,[]),
  (70000007232697,[]),
  (70000008253717,[(84944388534547,1751767)]),
  (70000008764227,[(76557794578807,193993)]),
  (70000001106577,[(97764160970017,18695051)]),
  (70000001617087,[]),
  (70000002127597,[(76538398261867,12222523)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_R97 : List (ℕ × List (ℕ × ℕ)) := [
  (70000003659127,[(90927123632887,217489)]),
  (70000004680147,[]),
  (70000006241707,[]),
  (70000006752217,[(76596416732377,352049)]),
  (70000007262727,[]),
  (70000008794257,[]),
  (70000000115587,[]),
  (70000000626097,[]),
  (70000002668137,[(70925614985767,2520631),(87647541056617,16526501)]),
  (70000003689157,[(79273305016447,11996939)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_R98 : List (ℕ × List (ℕ × ℕ)) := [
  (70000004199667,[(93646558360897,1449863)]),
  (70000005821287,[]),
  (70000006331797,[(98598475330897,4989277)]),
  (70000008373837,[(81857607807517,16354769)]),
  (70000009394857,[(74159013373987,116969)]),
  (70000000205677,[]),
  (70000002247717,[(80884926467887,28640779)]),
  (70000002758227,[]),
  (70000003268737,[]),
  (70000004800267,[(79683874605877,3007313),(93595257301087,6857777)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_R99 : List (ℕ × List (ℕ × ℕ)) := [
  (70000005370837,[]),
  (70000006391857,[(99553468069597,811501)]),
  (70000006902367,[]),
  (70000008944407,[(73382300547097,219787),(80493705868117,126173)]),
  (70000000265737,[(72008495674657,693317),(80285444845147,5810177)]),
  (70000000776247,[]),
  (70000002818287,[]),
  (70000003328797,[(89146832500267,619033)]),
  (70000003839307,[(84352615732927,11360633),(92698529699317,11963389)]),
  (70000005520987,[(77970609382207,213977)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_R100 : List (ℕ × List (ℕ × ℕ)) := [
  (70000006542007,[(78342477118447,1788931)]),
  (70000007052517,[]),
  (70000009094557,[(75609019731787,12340841)]),
  (70000009605067,[]),
  (70000000415887,[]),
  (70000001947417,[(82644217141027,143519)]),
  (70000002968437,[]),
  (70000003478947,[(70032623536417,7056593)]),
  (70000006574347,[(92561058727987,1731251)]),
  (70000007595367,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_R101 : List (ℕ × List (ℕ × ℕ)) := [
  (70000008105877,[(80568256846927,746843)]),
  (70000000448227,[(97371652656127,104281),(98041590845047,1194979)]),
  (70000000958737,[(83628899582077,53837239),(90237647567917,931757)]),
  (70000001469247,[(81347048020087,1541389)]),
  (70000003000777,[(71293282067857,156319)]),
  (70000004021797,[]),
  (70000004532307,[]),
  (70000005583357,[]),
  (70000006093867,[]),
  (70000006604377,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_R102 : List (ℕ × List (ℕ × ℕ)) := [
  (70000008135907,[(88549588595317,251917)]),
  (70000009156927,[(90441640246807,364127)]),
  (70000009667437,[(90651571147987,173309)]),
  (70000002009787,[(72168542303707,172009),(78183329772397,7848877)]),
  (70000003030807,[(78346964563717,223361)]),
  (70000003541317,[]),
  (70000005102877,[(98682415219237,166541)]),
  (70000007144917,[]),
  (70000008165937,[(75787415501647,288689),(97864540421497,2995193)]),
  (70000008676447,[(93560584785517,12294647)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_R103 : List (ℕ × List (ℕ × ℕ)) := [
  (70000001018797,[]),
  (70000001529307,[]),
  (70000002039817,[]),
  (70000003571347,[(73052602710937,125303),(80091376753237,2560837)]),
  (70000004592367,[]),
  (70000006724497,[(72865712237167,773023),(91827587719717,1501943)]),
  (70000007235007,[]),
  (70000007745517,[]),
  (70000009277047,[(76690971835327,641387)]),
  (70000000598377,[(82707991253737,704947)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_R104 : List (ℕ × List (ℕ × ℕ)) := [
  (70000001108887,[]),
  (70000003150927,[]),
  (70000004171947,[(94836516302377,52167019)]),
  (70000004682457,[(90896308741087,4352941)]),
  (70000005253027,[(90456011283487,4563529)]),
  (70000007295067,[(78467050990177,12183401)]),
  (70000007805577,[]),
  (70000008316087,[]),
  (70000000147927,[(84511056477697,24643067)]),
  (70000001168947,[(72396998261437,7080769),(73737573016957,659657)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_R105 : List (ℕ × List (ℕ × ℕ)) := [
  (70000001679457,[]),
  (70000003721497,[]),
  (70000004742517,[]),
  (70000006424197,[(85461865166527,2100173)]),
  (70000007445217,[]),
  (70000007955727,[(76389513848497,163819)]),
  (70000000298077,[(92625797882467,8136203)]),
  (70000001319097,[(79815466818937,1457887),(80726461703737,7452293)]),
  (70000001829607,[(95480049592777,514379)]),
  (70000003871647,[(96321722835187,781673)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_R106 : List (ℕ × List (ℕ × ℕ)) := [
  (70000004382157,[]),
  (70000004892667,[]),
  (70000005463237,[(85939573938067,931417),(86425829097457,2081537)]),
  (70000006994767,[]),
  (70000008015787,[(70259804512747,557423)]),
  (70000008526297,[(84168801594727,222977),(89142899623627,4874743),(96620157852067,192781)]),
  (70000000868647,[]),
  (70000001889667,[(71059547526817,518893),(81888378439717,327071),(90710566584487,169307)]),
  (70000002400177,[]),
  (70000004442217,[(76374902601847,101273),(89557848277747,11514179)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_R107 : List (ℕ × List (ℕ × ℕ)) := [
  (70000004952727,[]),
  (70000006003777,[(91667881603147,848707)]),
  (70000007024797,[]),
  (70000007535307,[(94748077892317,83807921),(95211441783307,4295383)]),
  (70000009577347,[(83482559277967,207673),(88462098832957,923177),(93522068217427,1111433)]),
  (70000000388167,[(72673390147207,1906607),(85860225398797,625831)]),
  (70000000898677,[(81961804102027,223919)]),
  (70000002430207,[]),
  (70000003451227,[]),
  (70000003961737,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_R108 : List (ℕ × List (ℕ × ℕ)) := [
  (70000005592387,[(93673311498637,1594477)]),
  (70000006102897,[]),
  (70000008144937,[]),
  (70000008655447,[]),
  (70000009165957,[]),
  (70000000997797,[(96214189197997,703663)]),
  (70000002018817,[(78468558865567,6807217)]),
  (70000002529327,[]),
  (70000004571367,[]),
  (70000005141937,[(79159742498707,60099289)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_R109 : List (ℕ × List (ℕ × ℕ)) := [
  (70000006162957,[(78747496995037,782009)]),
  (70000006673467,[]),
  (70000008715507,[(80607599399197,7240439)]),
  (70000009226017,[(70878490749937,780667),(73048020412237,3104603),(99124589410717,1180351)]),
  (70000000036837,[]),
  (70000001568367,[]),
  (70000002589387,[(83430552251917,5598139),(89261385099757,1287623)]),
  (70000003099897,[(76233605875297,230683)]),
  (70000005171967,[]),
  (70000006703497,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_R110 : List (ℕ × List (ℕ × ℕ)) := [
  (70000007724517,[(82318478228857,7293547)]),
  (70000008235027,[(73382649026557,3233773),(74853956203897,5395729),(99597021520867,9695017)]),
  (70000000577377,[]),
  (70000001598397,[(94878067200787,1458911)]),
  (70000002108907,[(83324301367177,11997977)]),
  (70000004150947,[]),
  (70000004661457,[]),
  (70000005232027,[(71308338217987,1360069)]),
  (70000005742537,[]),
  (70000007274067,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_R111 : List (ℕ × List (ℕ × ℕ)) := [
  (70000008295087,[]),
  (70000008805597,[(99200508463927,7800259)]),
  (70000001147947,[]),
  (70000002168967,[]),
  (70000002679477,[(84860548539637,8196029)]),
  (70000004721517,[(86108483598007,5680237)]),
  (70000006283077,[(97928798984887,3938357)]),
  (70000007304097,[]),
  (70000007814607,[(72361174252237,338803)]),
  (70000000156957,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_R112 : List (ℕ × List (ℕ × ℕ)) := [
  (70000000667467,[]),
  (70000001177977,[]),
  (70000002709507,[(77752101654097,292667)]),
  (70000003730527,[(71942686742797,152189)]),
  (70000004241037,[(94279938459577,4272409)]),
  (70000005292087,[]),
  (70000005802597,[]),
  (70000006313107,[(71077729169317,181061)]),
  (70000007844637,[(73112570467807,508297)]),
  (70000008865657,[(91217382362977,177173),(91669484913877,128321)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_R113 : List (ℕ × List (ℕ × ℕ)) := [
  (70000009376167,[(87102037199047,292351),(93395118473527,533857)]),
  (70000001718517,[(75767563488487,8041457),(81023292016537,2999303)]),
  (70000002739537,[(85741018560067,17285161)]),
  (70000003250047,[(89367209378317,1097443)]),
  (70000005382177,[(77613311462557,2922973)]),
  (70000007424217,[(98224184785597,2021573)]),
  (70000008445237,[]),
  (70000008955747,[]),
  (70000001298097,[(71276092514497,7867987),(80308502040637,1200751)]),
  (70000001808607,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_R114 : List (ℕ × List (ℕ × ℕ)) := [
  (70000002319117,[]),
  (70000003850647,[(99409357234057,2616812273)]),
  (70000004871667,[(80623920133627,1208651)]),
  (70000005442237,[(81703137312667,2619413),(95484932149477,4394743)]),
  (70000005952747,[(88218235302067,637073),(89811651876817,1191551),(96987453439747,615403)]),
  (70000007994787,[(77942366358727,12365501)]),
  (70000009015807,[(71817643624597,406883),(74492080950157,7366573)]),
  (70000009526317,[]),
  (70000001868667,[]),
  (70000002379177,[(77098070626447,1128691)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_R115 : List (ℕ × List (ℕ × ℕ)) := [
  (70000002889687,[]),
  (70000004421217,[(83259878338507,392983),(88201055619547,1510687),(98700911846407,25486211)]),
  (70000006045147,[]),
  (70000007066167,[]),
  (70000007576677,[]),
  (70000009618717,[]),
  (70000000940047,[(71127134017117,1763747)]),
  (70000001450557,[(82137747330817,600011),(89427840341017,2717174527)]),
  (70000003492597,[]),
  (70000004003107,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_R116 : List (ℕ × List (ℕ × ℕ)) := [
  (70000004513617,[(78733576290547,2212039),(87602284148557,11566931),(92861378469037,676147)]),
  (70000005054157,[]),
  (70000006075177,[]),
  (70000006585687,[(96668111178817,18078623)]),
  (70000008627727,[(83668734178207,518099),(99744719093197,671837)]),
  (70000009138237,[]),
  (70000009648747,[]),
  (70000001480587,[]),
  (70000002501607,[]),
  (70000003012117,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_R117 : List (ℕ × List (ℕ × ℕ)) := [
  (70000005624727,[(71654549645857,4693463)]),
  (70000006645747,[]),
  (70000007156257,[]),
  (70000009198297,[]),
  (70000000009117,[(81386805589267,2126303)]),
  (70000000519627,[(76536291821167,724837)]),
  (70000002051157,[(85804744834987,235891)]),
  (70000003072177,[(70352567404297,527929),(80595847431277,13632887),(83106650986537,10254449)]),
  (70000003582687,[(79464059013517,11166853)]),
  (70000005144247,[(85657235042557,55894169)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_R118 : List (ℕ × List (ℕ × ℕ)) := [
  (70000005654757,[]),
  (70000007186287,[(84348671306077,357817),(94043356266037,542263)]),
  (70000008207307,[]),
  (70000008717817,[(83736709695817,1483861)]),
  (70000001060167,[(92071577757337,124477)]),
  (70000002081187,[]),
  (70000002591697,[]),
  (70000004633737,[]),
  (70000006195297,[]),
  (70000007216317,[(98021043970027,4937573)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_R119 : List (ℕ × List (ℕ × ℕ)) := [
  (70000007726827,[]),
  (70000000069177,[(74269144028257,182453)]),
  (70000000579687,[(84752889580537,369469)]),
  (70000001090197,[(86560175130607,5308351),(88067332362187,7757683)]),
  (70000002621727,[(71600917056847,854351)]),
  (70000003642747,[(74699930234107,817123),(82828338351937,74661949),(99452045361847,580379)]),
  (70000004153257,[]),
  (70000005774877,[]),
  (70000006285387,[(79962693680047,4316003),(99043603758277,162847)]),
  (70000006795897,[(87013495848457,1644689),(91416786520237,2386591)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_R120 : List (ℕ × List (ℕ × ℕ)) := [
  (70000008327427,[(98202235290337,4232827)]),
  (70000009348447,[(90243495171007,182473)]),
  (70000000159267,[(79238964583957,335249),(92561062012597,6070907),(93947448403987,2786429)]),
  (70000002201307,[]),
  (70000003222327,[(93612152583127,3030149)]),
  (70000003732837,[]),
  (70000006345447,[(76824000152077,9663449),(89416128010387,285937)]),
  (70000006855957,[(99278996405767,6713797)]),
  (70000007366467,[(87615051793447,14976859)]),
  (70000008897997,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_R121 : List (ℕ × List (ℕ × ℕ)) := [
  (70000000219327,[(88227880760197,1912061),(93552622582597,227159),(98868537687097,433373)]),
  (70000000729837,[]),
  (70000002771877,[]),
  (70000003792897,[(84476170337737,1503371)]),
  (70000004303407,[(94244069068327,638663)]),
  (70000005474577,[(96325032032407,176741)]),
  (70000006495597,[(71956715259607,2503817)]),
  (70000007006107,[]),
  (70000009048147,[(82779699811987,476299),(98341756352017,150323)]),
  (70000000369477,[(78353460694687,1417399),(79468478858947,266111)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_R122 : List (ℕ × List (ℕ × ℕ)) := [
  (70000000879987,[(77236910489917,3738659)]),
  (70000002922027,[(90959801151397,1256777)]),
  (70000003432537,[]),
  (70000003943047,[(75924700691017,3360299),(86441628372277,1706791)]),
  (70000005536947,[]),
  (70000006557967,[(98588921362417,4052687),(99253165833307,39547643)]),
  (70000007068477,[(90174819085837,3375247)]),
  (70000009110517,[(81410947519387,711973),(81798246441397,462863),(95469367815307,3273079)]),
  (70000009621027,[(94538615172487,4054711)]),
  (70000000431847,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_R123 : List (ℕ × List (ℕ × ℕ)) := [
  (70000001963377,[]),
  (70000002984397,[(96599036085037,3380991869)]),
  (70000003494907,[(98857657910497,194149)]),
  (70000005056467,[(89044327904017,309857)]),
  (70000005566977,[(91917308694697,8315201)]),
  (70000007098507,[(89151036235747,6881263)]),
  (70000008119527,[(95145639670567,2432219),(97494051015847,2485481)]),
  (70000008630037,[(70163361109327,1232851),(71821852904287,640153)]),
  (70000000972387,[(74145415685827,179969),(99600011462437,15899129)]),
  (70000001993407,[(73420064188957,111779)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_R124 : List (ℕ × List (ℕ × ℕ)) := [
  (70000002503917,[(87352030136857,249187)]),
  (70000004545957,[(74560750285507,18394511),(81520064467327,2253497)]),
  (70000006678087,[]),
  (70000007699107,[(91817345821687,1911433)]),
  (70000008209617,[(97320989236957,14190181)]),
  (70000000551967,[]),
  (70000001062477,[]),
  (70000001572987,[(70563708757027,5533939),(82721542695277,5874917)]),
  (70000003104517,[(86441326843357,544781)]),
  (70000004125537,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_R125 : List (ℕ × List (ℕ × ℕ)) := [
  (70000004636047,[]),
  (70000005206617,[(93163524505537,1824731),(98243999034667,9696979)]),
  (70000007248657,[(73142299421677,2239883)]),
  (70000008269677,[(74407227315907,3024023),(85119176964307,173543)]),
  (70000008780187,[]),
  (70000001122537,[]),
  (70000001633047,[(98933168135287,606017)]),
  (70000002143557,[(70779420733507,11989553),(85532270935597,15592991)]),
  (70000003675087,[(88171422320467,12849181)]),
  (70000004696107,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_R126 : List (ℕ × List (ℕ × ℕ)) := [
  (70000005356767,[]),
  (70000007398807,[]),
  (70000007909317,[]),
  (70000008419827,[(99865412127967,34633451)]),
  (70000000251667,[(96095551543477,2922341)]),
  (70000001272687,[(81430862844817,336577)]),
  (70000001783197,[]),
  (70000003825237,[]),
  (70000004846257,[(76344319883317,269891)]),
  (70000005416827,[(94905579340057,379667)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_R127 : List (ℕ × List (ℕ × ℕ)) := [
  (70000005927337,[(70250849610427,720793)]),
  (70000007969377,[]),
  (70000008479887,[(81680530372927,308639),(86577671061367,232049)]),
  (70000008990397,[]),
  (70000000822237,[(75935561223007,53733541)]),
  (70000001843257,[]),
  (70000002353767,[(83533465727197,1271503)]),
  (70000004395807,[]),
  (70000005957367,[]),
  (70000006978387,[(70288175068597,88121519)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_R128 : List (ℕ × List (ℕ × ℕ)) := [
  (70000007488897,[(77290178096617,4531357),(97008047417767,574949)]),
  (70000009530937,[(98362009787527,535159)]),
  (70000000852267,[]),
  (70000001362777,[(86517758658817,495851)]),
  (70000003404817,[]),
  (70000003915327,[]),
  (70000004425837,[]),
  (70000006527937,[(93266051550157,2548621)]),
  (70000007548957,[(88834855891267,11605361),(96040028115517,2673523)]),
  (70000008059467,[(99941282742787,14458603)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_R129 : List (ℕ × List (ℕ × ℕ)) := [
  (70000000401817,[(87967618860607,921629)]),
  (70000001422837,[]),
  (70000001933347,[(97013182697917,355951)]),
  (70000003975387,[]),
  (70000004485897,[]),
  (70000004996407,[(93036186765007,183301)]),
  (70000005028747,[(79342697938297,1255021),(95752875972547,230389)]),
  (70000005539257,[]),
  (70000006049767,[(80237631157477,54810479)]),
  (70000007581297,[(81676339208257,6624941),(98840415948067,5174903)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_R130 : List (ℕ × List (ℕ × ℕ)) := [
  (70000008602317,[(92082953336167,48913687)]),
  (70000009112827,[(95673788784367,643073)]),
  (70000001455177,[]),
  (70000002476197,[(87626948422807,518989)]),
  (70000002986707,[(93198382971487,1255237)]),
  (70000005599317,[(79768611896767,1263113)]),
  (70000006109827,[(94464215038987,739003)]),
  (70000006620337,[(83466610030597,836749)]),
  (70000008151867,[(70475942841097,902401),(91389163159087,2249921),(97022015634337,464419)]),
  (70000009172887,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_R131 : List (ℕ × List (ℕ × ℕ)) := [
  (70000009683397,[(93661540165987,4737151)]),
  (70000002025747,[(99365580708187,8362091)]),
  (70000003046767,[]),
  (70000003557277,[(88427426120827,242279),(90199898972977,21409177)]),
  (70000005749467,[]),
  (70000006259977,[(96785603198077,1905199)]),
  (70000008302017,[]),
  (70000009323037,[]),
  (70000000133857,[]),
  (70000002175897,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_R132 : List (ℕ × List (ℕ × ℕ)) := [
  (70000002686407,[(86849625176107,7285099),(88721287058197,115631)]),
  (70000003196917,[]),
  (70000004728447,[]),
  (70000005299017,[(92213284767397,312937)]),
  (70000006320037,[(94379372060767,283181)]),
  (70000006830547,[(83584606969657,173491)]),
  (70000008872587,[]),
  (70000000193917,[]),
  (70000000704427,[]),
  (70000002746467,[(88039137019627,169937)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_R133 : List (ℕ × List (ℕ × ℕ)) := [
  (70000003256977,[(78101378338777,6850087)]),
  (70000003767487,[(91207338085657,940921)]),
  (70000005329047,[(77345590265737,803611)]),
  (70000005839557,[]),
  (70000007881597,[(83747882902477,703309)]),
  (70000008392107,[]),
  (70000008902617,[]),
  (70000000734457,[]),
  (70000001755477,[(71555250050077,613049)]),
  (70000002265987,[(82288859616757,292549)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_R134 : List (ℕ × List (ℕ × ℕ)) := [
  (70000004308027,[(95696238761917,1718011)]),
  (70000005899617,[]),
  (70000006410127,[]),
  (70000008452167,[(78033786394357,146617),(93187427787247,754181)]),
  (70000008962677,[(79393421551237,834569),(82831428173287,17853631)]),
  (70000009473187,[]),
  (70000001305027,[(73069642799947,120823)]),
  (70000002326047,[]),
  (70000002836557,[(85440434963677,7622053),(96213453860317,421381),(97022805693607,1265083)]),
  (70000004878597,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_R135 : List (ℕ × List (ℕ × ℕ)) := [
  (70000006440157,[]),
  (70000007461177,[]),
  (70000007971687,[]),
  (70000000314037,[(72474071143267,11517731)]),
  (70000001335057,[]),
  (70000001845567,[(74247302102767,1857151),(83117998397227,173729),(87676484109007,2263321)]),
  (70000003887607,[(89642283524587,2993797)]),
  (70000004398117,[(71569113549727,1230181)]),
  (70000004908627,[(82967685364357,816469)]),
  (70000005449167,[(92307759898147,742531),(97853198767117,468691)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_R136 : List (ℕ × List (ℕ × ℕ)) := [
  (70000006470187,[(75954975950647,6640793)]),
  (70000006980697,[]),
  (70000009022737,[(99660448581487,572909)]),
  (70000009533247,[(79245443651167,4512317),(92243144647447,3345721)]),
  (70000000344067,[(93374032015057,8802943)]),
  (70000001875597,[]),
  (70000002896617,[(76074559855087,160711),(79037650255357,2319337)]),
  (70000003407127,[(86267043116047,7561843),(86461357005817,14873017)]),
  (70000006089037,[]),
  (70000007110057,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_R137 : List (ℕ × List (ℕ × ℕ)) := [
  (70000007620567,[(97161370549267,453797)]),
  (70000009662607,[(81453714004687,1896689)]),
  (70000000983937,[(98283928435717,154333)]),
  (70000001494447,[(77034565871287,2885527)]),
  (70000003536487,[(75308100690847,219517),(88552280509717,6516379),(92501460794767,1191191)]),
  (70000004046997,[(85270303611517,11612311)]),
  (70000004557507,[]),
  (70000005128077,[]),
  (70000006659607,[(70460557640497,316583)]),
  (70000007680627,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_R138 : List (ℕ × List (ℕ × ℕ)) := [
  (70000008191137,[]),
  (70000000533487,[(70651965196837,19438219)]),
  (70000001554507,[(71552921923507,451361),(81629570975977,353567)]),
  (70000002065017,[(82177565172727,1440883),(87153467343967,18540127),(97016247931627,115499)]),
  (70000004107057,[]),
  (70000004617567,[(92145444454087,10882021)]),
  (70000006809757,[]),
  (70000007830777,[]),
  (70000008341287,[(86456686689397,580807)]),
  (70000000683637,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_R139 : List (ℕ × List (ℕ × ℕ)) := [
  (70000001194147,[(85243296821707,885931)]),
  (70000001704657,[]),
  (70000003236187,[]),
  (70000004257207,[]),
  (70000004767717,[(74367522982777,137147),(87515578873747,212923)]),
  (70000005338287,[]),
  (70000007380327,[]),
  (70000008401347,[]),
  (70000008911857,[(70690180654117,13130581),(90095157375247,27358469)]),
  (70000001254207,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_R140 : List (ℕ × List (ℕ × ℕ)) := [
  (70000001764717,[(81839889564457,254773)]),
  (70000002275227,[(70241136568627,707099)]),
  (70000003806757,[]),
  (70000004827777,[(70700128451977,358289),(78033191088877,700241),(92972246239897,649577)]),
  (70000006389337,[]),
  (70000006899847,[(90241698279757,2266549)]),
  (70000007410357,[(74990119627447,13912201),(76168612563067,179749)]),
  (70000008941887,[(71265634192777,5874263),(96737068631227,142963)]),
  (70000000263217,[(77888389551997,5316613)]),
  (70000000773727,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_R141 : List (ℕ × List (ℕ × ℕ)) := [
  (70000002815767,[]),
  (70000003836787,[(72144556797337,340397),(72596795143897,172999)]),
  (70000004347297,[(94445192184367,9297263)]),
  (70000006959907,[]),
  (70000007470417,[]),
  (70000007980927,[]),
  (70000009512457,[]),
  (70000000833787,[(76752449726977,384847)]),
  (70000001344297,[]),
  (70000003386337,[(78582987476017,11042209),(88784035052737,144539)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_R142 : List (ℕ × List (ℕ × ℕ)) := [
  (70000004407357,[]),
  (70000004917867,[(79222091881957,2326279)]),
  (70000005968917,[(70314431119957,324223)]),
  (70000006479427,[(80398093558807,422209),(97416393657607,479903)]),
  (70000008521467,[]),
  (70000009542487,[]),
  (70000000353307,[(99667578883897,118259)]),
  (70000002395347,[(73107705473827,1748849)]),
  (70000002905857,[]),
  (70000003416367,[(97845495180457,6071911)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_R143 : List (ℕ × List (ℕ × ℕ)) := [
  (70000004947897,[]),
  (70000005488437,[(89598539523517,11180789)]),
  (70000007530477,[(70404174213397,614179),(72320328573517,307169),(72522344017147,1530131)]),
  (70000008040987,[(96184088403427,35386343)]),
  (70000008551497,[]),
  (70000000383337,[]),
  (70000001404357,[(70061642934307,2234431),(90447985791187,674987)]),
  (70000001914867,[(74128645864297,1242317)]),
  (70000003956907,[(72195974974147,5844931)]),
  (70000004977927,[(81391999892227,147316241)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_R144 : List (ℕ × List (ℕ × ℕ)) := [
  (70000005027823,[]),
  (70000006048843,[]),
  (70000006559353,[]),
  (70000008601393,[]),
  (70000009111903,[]),
  (70000009622413,[(82343699320753,492463),(89000586868063,172999),(89056466782153,18436871)]),
  (70000001454253,[]),
  (70000002475273,[]),
  (70000002985783,[(89725331368543,170197)]),
  (70000005057853,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_R145 : List (ℕ × List (ℕ × ℕ)) := [
  (70000006589383,[(71416704512023,1176899),(95325412194883,354737)]),
  (70000007610403,[]),
  (70000008120913,[(77502970527853,103319)]),
  (70000000463263,[(76829028409003,398023),(81731746419193,485543)]),
  (70000001484283,[]),
  (70000001994793,[]),
  (70000004036833,[(91108062027853,62836859),(95440991148373,1363963)]),
  (70000004547343,[(77436785969413,159079)]),
  (70000005598393,[(97926159984523,7557943)]),
  (70000006619413,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_R146 : List (ℕ × List (ℕ × ℕ)) := [
  (70000007129923,[]),
  (70000009171963,[]),
  (70000009682473,[(94020079506223,3401729983297)]),
  (70000000493293,[]),
  (70000002024823,[]),
  (70000003045843,[(91819145310763,104147)]),
  (70000003556353,[(81081181604293,688543),(86814949654303,7100809)]),
  (70000005177973,[]),
  (70000005688483,[(75370937434663,248033)]),
  (70000006198993,[(81502402984873,324209),(81894542052193,16212137)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_R147 : List (ℕ × List (ℕ × ℕ)) := [
  (70000007730523,[(73177655273593,6903209)]),
  (70000008751543,[(74384433526273,453559)]),
  (70000009262053,[(78065951376283,3177737)]),
  (70000001604403,[(97400267897803,9613777)]),
  (70000002625423,[(86625504077983,1315151)]),
  (70000003135933,[(80580172795993,3562051)]),
  (70000005748543,[]),
  (70000006259053,[(89924139488053,1730087)]),
  (70000006769563,[(74570946883303,1120771)]),
  (70000008301093,[(99310463645263,6689699)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_R148 : List (ℕ × List (ℕ × ℕ)) := [
  (70000009322113,[]),
  (70000000132933,[(72411983246473,4144237),(77629902382903,81522689)]),
  (70000002174973,[(97955692117153,6261839)]),
  (70000003195993,[(76864619304343,102359),(80183853222343,134327)]),
  (70000003706503,[]),
  (70000005898693,[(96863336152453,23551993)]),
  (70000006409203,[]),
  (70000008451243,[]),
  (70000009472263,[]),
  (70000000283083,[(70875494302483,192781),(93685101012373,33960671)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_R149 : List (ℕ × List (ℕ × ℕ)) := [
  (70000002325123,[(79602482031943,6014111),(94765483625683,14661319)]),
  (70000002835633,[(82741282827073,139597),(93192330213853,198223)]),
  (70000003346143,[]),
  (70000004877673,[]),
  (70000005448243,[(98724715912693,1295881)]),
  (70000006469263,[]),
  (70000006979773,[]),
  (70000009021813,[(73044295527073,1180133)]),
  (70000000343143,[]),
  (70000000853653,[(70436506303033,19301981),(75022742827903,27776741)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_R150 : List (ℕ × List (ℕ × ℕ)) := [
  (70000002895693,[]),
  (70000003406203,[]),
  (70000003916713,[(81701205548833,799481)]),
  (70000005478273,[]),
  (70000005988783,[]),
  (70000008030823,[(77421851930293,102181),(86720867135773,404119)]),
  (70000008541333,[]),
  (70000009051843,[]),
  (70000000883683,[(73561232367493,660137)]),
  (70000001904703,[(77459141112223,610783)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_R151 : List (ℕ × List (ℕ × ℕ)) := [
  (70000002415213,[(74875648590613,2543287)]),
  (70000004457253,[(70901784636553,261059),(76602467043973,1127381),(78069710051203,665813)]),
  (70000006081183,[(92620420337623,6856037)]),
  (70000007102203,[]),
  (70000007612713,[(91631955560323,137639),(94470036355873,5798827)]),
  (70000009654753,[]),
  (70000000465573,[(81492901254943,2615089),(91869687815083,18641941)]),
  (70000000976083,[]),
  (70000002507613,[]),
  (70000003528633,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_R152 : List (ℕ × List (ℕ × ℕ)) := [
  (70000004039143,[(71257209959113,97161679)]),
  (70000006651753,[]),
  (70000007672773,[]),
  (70000008183283,[]),
  (70000000525633,[(76719150383053,8557777)]),
  (70000001036143,[(93398718418183,799633)]),
  (70000001546653,[(88908810025213,109481)]),
  (70000003078183,[(94001594992483,7237151)]),
  (70000004099203,[(91273693996663,1488931),(96869920442473,2492593)]),
  (70000004609713,[(78122816006413,9121993)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_R153 : List (ℕ × List (ℕ × ℕ)) := [
  (70000006801903,[]),
  (70000007312413,[(95831057757613,15901381)]),
  (70000007822923,[]),
  (70000009354453,[(86043209317243,172031),(97588701825793,18778049)]),
  (70000000675783,[]),
  (70000001186293,[]),
  (70000003228333,[]),
  (70000004249353,[(75485780325133,6913129)]),
  (70000004759863,[]),
  (70000005330433,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_R154 : List (ℕ × List (ℕ × ℕ)) := [
  (70000007372473,[(73474290835123,2509237)]),
  (70000007882983,[(89177361978883,5506511)]),
  (70000008393493,[(94531416774973,412019)]),
  (70000000225333,[]),
  (70000001246353,[]),
  (70000001756863,[(71229214371493,5041111)]),
  (70000003798903,[(82236996907243,223711)]),
  (70000004819923,[(99097057284403,679381)]),
  (70000005360463,[(70732283457013,1443899),(95561123132653,106453)]),
  (70000006381483,[(74845767811993,887069)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_R155 : List (ℕ × List (ℕ × ℕ)) := [
  (70000006891993,[(73123248873853,171079)]),
  (70000008934033,[]),
  (70000000255363,[(72951305532283,569083)]),
  (70000000765873,[(71905611562963,409391),(88579136180713,10240207)]),
  (70000002807913,[]),
  (70000003318423,[]),
  (70000003828933,[]),
  (70000005931033,[(85056233337253,11439277)]),
  (70000006952053,[]),
  (70000007462563,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_R156 : List (ℕ × List (ℕ × ℕ)) := [
  (70000009504603,[(80055949718923,343933)]),
  (70000000825933,[]),
  (70000001336443,[(80110453808563,1971481)]),
  (70000003378483,[]),
  (70000003888993,[]),
  (70000004399503,[]),
  (70000005961063,[(76464015172723,15075251)]),
  (70000006471573,[]),
  (70000008513613,[(75370377677773,841019),(82922158624483,11792351)]),
  (70000009024123,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_R157 : List (ℕ × List (ℕ × ℕ)) := [
  (70000009534633,[(81331429884883,156539),(89291470783693,310181)]),
  (70000001366473,[(75594637063123,135329)]),
  (70000002387493,[]),
  (70000002898003,[(74870032952893,19800553),(91132591405033,2377283)]),
  (70000004940043,[(90542270313673,1407041)]),
  (70000006501603,[(72518986895533,15444859),(80388995271763,2040211),(90121285929853,127601)]),
  (70000007522623,[(88345341609703,196277)]),
  (70000008033133,[]),
  (70000000375483,[]),
  (70000001396503,[(70306434002983,180629)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_R158 : List (ℕ × List (ℕ × ℕ)) := [
  (70000001907013,[(75998057410453,320539)]),
  (70000003949053,[]),
  (70000004459563,[(84234997912243,431513)]),
  (70000004970073,[(91279272189283,7043383)]),
  (70000005152563,[]),
  (70000005663073,[(75309227981473,164267),(78344086388053,4281833)]),
  (70000007705113,[(87118224310603,14890019),(92245325249563,1213909)]),
  (70000008726133,[]),
  (70000009236643,[(87631261845613,1889677)]),
  (70000001578993,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_R159 : List (ℕ × List (ℕ × ℕ)) := [
  (70000002089503,[]),
  (70000002600013,[]),
  (70000004131543,[]),
  (70000005723133,[(82817903565883,3337601)]),
  (70000006233643,[(80985642335083,126473),(92970812091643,3310129)]),
  (70000008275683,[(92259758958853,2562719),(99040239956143,8488217)]),
  (70000009296703,[(74217560604673,4954091)]),
  (70000000107523,[(76261731983923,130631),(90485454396823,6842921)]),
  (70000002149563,[]),
  (70000002660073,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_R160 : List (ℕ × List (ℕ × ℕ)) := [
  (70000003170583,[(81491604201493,341311)]),
  (70000004702113,[]),
  (70000005242653,[(89652508352893,988217)]),
  (70000007284693,[(94238358932203,3103801)]),
  (70000007795203,[]),
  (70000008305713,[(72745185470443,2373247),(96800358472303,13018997)]),
  (70000000137553,[(70663963317433,108109)]),
  (70000001158573,[(91505610643933,9619901),(92138069230693,1243783),(93658844827033,691979)]),
  (70000001669083,[(89401263408943,12905803)]),
  (70000003711123,[(87623525667163,9409339),(89692857531763,1547573),(95313701790793,9455419)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_R161 : List (ℕ × List (ℕ × ℕ)) := [
  (70000004732143,[]),
  (70000005302713,[(94343530688893,1464299),(99847231791793,1345787)]),
  (70000005813223,[]),
  (70000007855263,[(78984869501023,18304717),(91653818904133,137219)]),
  (70000008365773,[]),
  (70000008876283,[]),
  (70000000708123,[]),
  (70000001729143,[]),
  (70000002239653,[]),
  (70000004281693,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_R162 : List (ℕ × List (ℕ × ℕ)) := [
  (70000005843253,[]),
  (70000006864273,[(72713301147973,210233),(88714472353993,7867931)]),
  (70000007374783,[]),
  (70000009416823,[]),
  (70000000738153,[]),
  (70000001248663,[]),
  (70000003290703,[(78037059728113,1015769)]),
  (70000003801213,[(90853522527253,86230201)]),
  (70000004311723,[(92174358924133,672181)]),
  (70000005873283,[(87160513127173,3851767),(87220932496183,104047)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_R163 : List (ℕ × List (ℕ × ℕ)) := [
  (70000006383793,[(89922170575723,217667)]),
  (70000008425833,[]),
  (70000008936343,[]),
  (70000009446853,[(94777886951233,4574533)]),
  (70000001278693,[(86641982504563,1209947)]),
  (70000002299713,[(80670282079873,19707407)]),
  (70000002810223,[]),
  (70000004852263,[]),
  (70000005452863,[(79970588395183,957659)]),
  (70000006984393,[(82448501833183,522413)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_R164 : List (ℕ × List (ℕ × ℕ)) := [
  (70000008005413,[(96318817061953,221623)]),
  (70000008515923,[(73160245115443,545873)]),
  (70000000858273,[]),
  (70000001879293,[(87781279593493,861997)]),
  (70000002389803,[(74807799233653,31125307)]),
  (70000004431843,[(81381707975053,5985439),(82237472824993,7307557)]),
  (70000004942353,[]),
  (70000005512923,[]),
  (70000006023433,[(88680638994433,1501723)]),
  (70000007554963,[(82661265103903,575863),(90764861414713,39999511)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_R165 : List (ℕ × List (ℕ × ℕ)) := [
  (70000008575983,[(81603505230733,945647)]),
  (70000009086493,[]),
  (70000001428843,[(70252183669153,2009387)]),
  (70000002449863,[]),
  (70000002960373,[(76296954411163,515741),(82339531491703,3209951),(94520188800523,1228693)]),
  (70000005002413,[(71540626164493,406789)]),
  (70000006055773,[(90228292464103,18069301)]),
  (70000006566283,[(75987780398323,7350611),(78820371169333,364747)]),
  (70000007076793,[]),
  (70000008608323,[(79163790735823,231481),(79751000268733,1341103)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_R166 : List (ℕ × List (ℕ × ℕ)) := [
  (70000009629343,[]),
  (70000000440163,[]),
  (70000002482203,[(86601865790233,1122587),(92689915017493,150159169)]),
  (70000003503223,[(72611906927353,340339),(89579002362643,384061)]),
  (70000004013733,[]),
  (70000006626343,[(72865906132813,27534239),(75763038641083,10369729),(76635031072393,113041)]),
  (70000007136853,[]),
  (70000007647363,[]),
  (70000009178893,[(96083193365953,1483423)]),
  (70000000500223,[(99506001594793,8181221)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_R167 : List (ℕ × List (ℕ × ℕ)) := [
  (70000001010733,[]),
  (70000003052773,[(76688385493513,4345577),(98344204378213,621703)]),
  (70000004073793,[]),
  (70000004584303,[(74250059553463,738319),(87433849102393,5301823)]),
  (70000005635353,[]),
  (70000006145863,[(78039526304533,177907)]),
  (70000008187903,[]),
  (70000009208923,[]),
  (70000000019743,[(71836898212873,497663),(81949465217413,5695831)]),
  (70000002061783,[(84973956697423,4202851)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_R168 : List (ℕ × List (ℕ × ℕ)) := [
  (70000002572293,[]),
  (70000003082803,[]),
  (70000004614333,[(85838376223393,400151)]),
  (70000005184903,[]),
  (70000006205923,[(76529226433453,142061),(90140442521923,117979)]),
  (70000006716433,[(73351259311123,6225137),(90674847452983,1389511)]),
  (70000008758473,[]),
  (70000000079803,[(97743198913153,181019),(98218153933693,1422991)]),
  (70000000590313,[]),
  (70000002632353,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_R169 : List (ℕ × List (ℕ × ℕ)) := [
  (70000003142863,[]),
  (70000003653373,[(80346701775133,749129)]),
  (70000005214933,[(70170622762033,237331),(97647264414493,5245733)]),
  (70000005725443,[]),
  (70000007767483,[(73512663203773,3047327)]),
  (70000008277993,[]),
  (70000008788503,[(86417034803893,482917)]),
  (70000000620343,[(76472991744943,2594701)]),
  (70000001641363,[]),
  (70000002151873,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_R170 : List (ℕ × List (ℕ × ℕ)) := [
  (70000004193913,[]),
  (70000005755473,[]),
  (70000006776493,[(88936517569693,584347)]),
  (70000007287003,[]),
  (70000009329043,[(86494332174043,1103191)]),
  (70000000650373,[(91365672708103,3356567)]),
  (70000001160883,[]),
  (70000003202923,[(73122895995943,246223)]),
  (70000003713433,[(85007606573683,4919269)]),
  (70000004223943,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_R171 : List (ℕ × List (ℕ × ℕ)) := [
  (70000005335053,[(71729430962983,325063),(95577787174663,2629261)]),
  (70000006356073,[(95060600724883,716033)]),
  (70000006866583,[]),
  (70000008908623,[]),
  (70000009419133,[]),
  (70000000229953,[(86087973961783,2500523)]),
  (70000001761483,[(99888471332443,18478549)]),
  (70000002782503,[]),
  (70000003293013,[(79603433569453,932207),(92456861376673,8508089)]),
  (70000005905623,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_R172 : List (ℕ × List (ℕ × ℕ)) := [
  (70000006926643,[]),
  (70000007437153,[(71541724664203,265339),(91037878471333,80199887)]),
  (70000009479193,[]),
  (70000000290013,[(81079102604293,283799)]),
  (70000000800523,[]),
  (70000002332053,[]),
  (70000003353073,[(83566804561033,2451667),(91092202350943,1233097)]),
  (70000003863583,[]),
  (70000005074023,[(77844270472993,1100381)]),
  (70000005584533,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_R173 : List (ℕ × List (ℕ × ℕ)) := [
  (70000007116063,[(86999674110373,1011553)]),
  (70000008137083,[(79273309464373,124131383),(90678767548393,1006987)]),
  (70000008647593,[(97874376388813,119783)]),
  (70000000989943,[]),
  (70000002010963,[(76585267047313,395513)]),
  (70000002521473,[]),
  (70000004563513,[]),
  (70000005134083,[]),
  (70000005644593,[]),
  (70000006155103,[(71455764729373,1030889),(98061655510843,160253)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_R174 : List (ℕ × List (ℕ × ℕ)) := [
  (70000007686633,[]),
  (70000008707653,[]),
  (70000009218163,[(89024835688813,1480669),(98179131519493,65922809)]),
  (70000001560513,[]),
  (70000002581533,[(72505490706673,3004097)]),
  (70000003092043,[(95272467789523,1195091)]),
  (70000006695643,[(78423741274903,170953),(91375388143063,182059),(98881105261963,23006149)]),
  (70000007716663,[]),
  (70000008227173,[(71030774884093,195457)]),
  (70000000569523,[(96391373006953,12719671)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_R175 : List (ℕ × List (ℕ × ℕ)) := [
  (70000001080033,[]),
  (70000001590543,[(70595494658713,423091),(74240376269083,4476019),(75932652084313,1815061)]),
  (70000003122073,[]),
  (70000004143093,[(88263666840373,174929),(99246266938843,11029363)]),
  (70000004653603,[(77280979955203,1255907)]),
  (70000005224173,[]),
  (70000007266213,[]),
  (70000008287233,[]),
  (70000008797743,[(91910910130063,8155493)]),
  (70000001140093,[(86412497400253,4232597)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_R176 : List (ℕ × List (ℕ × ℕ)) := [
  (70000001650603,[]),
  (70000002161113,[(90291055263433,88723571),(93932910570523,1163969)]),
  (70000003692643,[(96706276565923,151289)]),
  (70000004713663,[(79406880471943,3787649)]),
  (70000006275223,[(97409070187453,955039)]),
  (70000006785733,[]),
  (70000007296243,[(73215541828453,137413)]),
  (70000008827773,[]),
  (70000000149103,[(76191894257503,19364069)]),
  (70000000659613,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_R177 : List (ℕ × List (ℕ × ℕ)) := [
  (70000002701653,[(76501898902453,166237),(97536501141103,2171711)]),
  (70000003722673,[(77596771831603,9163723),(84075660367723,4086811)]),
  (70000004233183,[]),
  (70000005284233,[(72755706612613,489901)]),
  (70000005794743,[(78929103922693,511523)]),
  (70000007836783,[]),
  (70000008857803,[]),
  (70000009368313,[(87655850691433,219467)]),
  (70000001710663,[]),
  (70000002221173,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_R178 : List (ℕ × List (ℕ × ℕ)) := [
  (70000002731683,[]),
  (70000004263213,[]),
  (70000005374323,[(81454437193153,2747449),(81922932220153,1465027)]),
  (70000007416363,[]),
  (70000007926873,[]),
  (70000008437383,[]),
  (70000000269223,[(91200428408113,691897)]),
  (70000001290243,[]),
  (70000001800753,[]),
  (70000003842793,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_R179 : List (ℕ × List (ℕ × ℕ)) := [
  (70000004863813,[(83306543989693,6540949)]),
  (70000005434383,[]),
  (70000005944893,[(76740960705433,14873269)]),
  (70000007986933,[(90591014302813,561997)]),
  (70000008497443,[(76245095705803,1541651),(96454302823903,371339)]),
  (70000009007953,[(72263819657053,468509)]),
  (70000000839793,[(76623356558773,508693),(87870234410983,17262977),(97701054520093,147253)]),
  (70000001860813,[(71052942009073,3116077)]),
  (70000002371323,[]),
  (70000004413363,[(83514980177653,502717)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_R180 : List (ℕ × List (ℕ × ℕ)) := [
  (70000006548013,[]),
  (70000007569033,[(77439194514223,3882089),(78742658255803,8091241),(87632598735223,1363679)]),
  (70000008079543,[]),
  (70000000421893,[(76695046549663,3373219)]),
  (70000000932403,[(95249875051873,1122419)]),
  (70000001442913,[]),
  (70000002974443,[]),
  (70000003995463,[]),
  (70000004505973,[]),
  (70000006127593,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_R181 : List (ℕ × List (ℕ × ℕ)) := [
  (70000006638103,[(85930544701543,2599193),(92709890835103,1430921),(96012557682583,1978591)]),
  (70000007148613,[(74272410203533,119569),(90886592117863,102217),(94073367069223,490741)]),
  (70000008680143,[]),
  (70000000001473,[]),
  (70000000511983,[(77819289209203,10436353)]),
  (70000002554023,[(82198613989033,4143683)]),
  (70000003575043,[(90311610320473,788719)]),
  (70000004085553,[]),
  (70000006698163,[(94263305948353,1210999)]),
  (70000007208673,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_R182 : List (ℕ × List (ℕ × ℕ)) := [
  (70000007719183,[]),
  (70000009250713,[(86890719627253,9965029)]),
  (70000000572043,[]),
  (70000001082553,[(87598265045833,489989)]),
  (70000003124593,[(72439513958353,5708029)]),
  (70000004145613,[]),
  (70000004656123,[(85080946872463,5083669),(98224599104173,4669369)]),
  (70000005827293,[]),
  (70000006848313,[(72658439685373,3825181)]),
  (70000007358823,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_R183 : List (ℕ × List (ℕ × ℕ)) := [
  (70000009400863,[]),
  (70000000722193,[]),
  (70000001232703,[(83177524781893,16746407),(83417359316833,271127)]),
  (70000003274743,[(70251089450083,7464007)]),
  (70000003785253,[]),
  (70000004295763,[(80981197939183,4925077)]),
  (70000006397863,[(90831991812103,328121)]),
  (70000007418883,[]),
  (70000007929393,[(84244875666493,117037),(84471344028613,4801033),(86597225085913,172801)]),
  (70000000271743,[(84059051047513,2539463),(92282807118043,3076691)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_R184 : List (ℕ × List (ℕ × ℕ)) := [
  (70000001292763,[(72289099033693,12086801),(92947421198173,1863371)]),
  (70000001803273,[(84437398687183,3050833),(87206892974743,4330301)]),
  (70000003845313,[(70902424204153,8077171)]),
  (70000004355823,[(84408079076863,4850303)]),
  (70000004866333,[]),
  (70000005406873,[]),
  (70000006427893,[(79816529193943,604559),(88830131021173,59860327),(93633213815683,25710073)]),
  (70000006938403,[(71317021146913,1766152499),(75438885013033,80733481)]),
  (70000008980443,[]),
  (70000009490953,[(98903300947993,126241)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_R185 : List (ℕ × List (ℕ × ℕ)) := [
  (70000000301773,[(70029962644183,3416239)]),
  (70000001833303,[(71456487884323,1175351)]),
  (70000002854323,[]),
  (70000003364833,[(99520282403083,3393371)]),
  (70000005977443,[(86734890834133,7532449)]),
  (70000006998463,[(83774449470253,1037089)]),
  (70000007508973,[]),
  (70000009551013,[]),
  (70000000361833,[(97491337044643,319159)]),
  (70000000872343,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_R186 : List (ℕ × List (ℕ × ℕ)) := [
  (70000002403873,[(75285266487973,2035043),(95450243019673,1072711)]),
  (70000003424893,[(78847711454053,5345909)]),
  (70000003935403,[]),
  (70000005496963,[(78791979107383,236771)]),
  (70000006007473,[]),
  (70000007539003,[(74168003130763,169067)]),
  (70000008560023,[]),
  (70000009070533,[(73359467602963,133691),(77543797472683,11823809)]),
  (70000001412883,[]),
  (70000002433903,[(98773812729133,62867669)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_R187 : List (ℕ × List (ℕ × ℕ)) := [
  (70000002944413,[]),
  (70000004986453,[]),
  (70000005048823,[(76178377789363,1497911),(76208398329913,5112769)]),
  (70000005559333,[(86800237227553,3534967),(92466767026483,793343)]),
  (70000007601373,[(95753014340833,820073)]),
  (70000008622393,[(76720526136103,2324123),(98129827399453,7075643)]),
  (70000009132903,[(84017894424313,2080451)]),
  (70000001475253,[]),
  (70000001985763,[]),
  (70000002496273,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_R188 : List (ℕ × List (ℕ × ℕ)) := [
  (70000004027803,[(99013716755803,5610361)]),
  (70000005198973,[]),
  (70000005709483,[]),
  (70000007751523,[(98640350312353,519413)]),
  (70000008262033,[(76662628326133,1234901)]),
  (70000008772543,[]),
  (70000000604383,[]),
  (70000001625403,[]),
  (70000002135913,[(89719530104053,1417777),(93609658676383,1177147)]),
  (70000004177953,[(77265120486403,371929),(92200353959563,3309167),(95222748264493,20598913),(98827385861053,18817973)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_R189 : List (ℕ × List (ℕ × ℕ)) := [
  (70000005769543,[(70900282496893,6946393)]),
  (70000006280053,[]),
  (70000008322093,[]),
  (70000008832603,[]),
  (70000009343113,[]),
  (70000001174953,[(87410886526813,8245957),(88680420752773,4482649)]),
  (70000002195973,[]),
  (70000002706483,[]),
  (70000004748523,[(79211926437493,1300771)]),
  (70000006310083,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_R190 : List (ℕ × List (ℕ × ℕ)) := [
  (70000007331103,[(94642612958743,7731569)]),
  (70000007841613,[]),
  (70000000183963,[(76100756005123,1064689),(94430492990683,10648877)]),
  (70000001204983,[(88796749164973,1241197)]),
  (70000001715493,[]),
  (70000003757533,[]),
  (70000004268043,[]),
  (70000004778553,[]),
  (70000005349123,[]),
  (70000006880653,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_R191 : List (ℕ × List (ℕ × ℕ)) := [
  (70000007901673,[]),
  (70000008412183,[(92781534519523,5170013)]),
  (70000000754533,[(75085955608513,1024883),(96587054738023,576421)]),
  (70000001775553,[(92994484576843,9803369)]),
  (70000002286063,[(87934573901023,5570717)]),
  (70000004328103,[]),
  (70000004838613,[]),
  (70000005889663,[(72881968082773,4371529)]),
  (70000006910683,[(77272737475783,264889)]),
  (70000007421193,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_R192 : List (ℕ × List (ℕ × ℕ)) := [
  (70000009463233,[]),
  (70000000274053,[(73695776157853,879343)]),
  (70000000784563,[(77673619537363,398249)]),
  (70000002316093,[(75772840717423,23038423)]),
  (70000003337113,[(78557894328763,6543301),(92140593328633,123653)]),
  (70000003847623,[]),
  (70000005409183,[]),
  (70000005919693,[]),
  (70000007451223,[]),
  (70000008472243,[(83653010825233,20239987)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_R193 : List (ℕ × List (ℕ × ℕ)) := [
  (70000008982753,[]),
  (70000001325103,[(91719576272173,40875281)]),
  (70000002346123,[(97114835861893,229753)]),
  (70000002856633,[(83601480456343,2036513)]),
  (70000004898673,[]),
  (70000007030803,[]),
  (70000008051823,[(87490178669743,13391531)]),
  (70000008562333,[(97796177402773,705841)]),
  (70000000904683,[(71417891889193,5550497)]),
  (70000001415193,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_R194 : List (ℕ × List (ℕ × ℕ)) := [
  (70000001925703,[(86474333709613,3065893)]),
  (70000003457233,[(83247481170703,215279)]),
  (70000004478253,[]),
  (70000004988763,[(73538083312543,133963)]),
  (70000005081163,[]),
  (70000006102183,[]),
  (70000006612693,[(81095171613613,549533),(84611862120943,577271)]),
  (70000008654733,[]),
  (70000009675753,[(77377739385103,67471297)]),
  (70000000486573,[(74707715929003,2517311)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_R195 : List (ℕ × List (ℕ × ℕ)) := [
  (70000002528613,[]),
  (70000003039123,[]),
  (70000003549633,[(78497591568553,132157)]),
  (70000005651733,[(70165521161893,53671823),(76450309201423,144757)]),
  (70000006672753,[(86061936736933,761623)]),
  (70000007183263,[]),
  (70000009225303,[(82198446065893,2845363),(98012112564523,8274239)]),
  (70000000546633,[]),
  (70000001057143,[]),
  (70000003099183,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_R196 : List (ℕ × List (ℕ × ℕ)) := [
  (70000003609693,[(84200252772793,239231)]),
  (70000004120203,[]),
  (70000005681763,[(79299651367093,17887319)]),
  (70000006192273,[]),
  (70000008234313,[(97232382593503,23865137)]),
  (70000008744823,[(71943642326713,710207)]),
  (70000009255333,[]),
  (70000001087173,[]),
  (70000002108193,[(70661414269603,15466609),(71927708799103,136421),(95493939827443,3472583),(96069470933593,76500313),(99949036543513,9872657)]),
  (70000002618703,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_R197 : List (ℕ × List (ℕ × ℕ)) := [
  (70000004660743,[(70563052265863,22284709),(70725289280803,214177),(80591406561823,1742843)]),
  (70000005231313,[(89765082943693,10791047)]),
  (70000006252333,[(85243699567183,4034411)]),
  (70000006762843,[(70078710047503,943769),(84231207636733,467689),(98150194888903,186049)]),
  (70000008804883,[(80057995653793,130303),(99954601162573,1559473)]),
  (70000009315393,[]),
  (70000000126213,[(76393347096223,9011279)]),
  (70000001657743,[(92918147898733,697967)]),
  (70000002678763,[]),
  (70000003189273,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_R198 : List (ℕ × List (ℕ × ℕ)) := [
  (70000005261343,[(87647456352613,402049)]),
  (70000006792873,[]),
  (70000007813893,[]),
  (70000008324403,[]),
  (70000000666753,[(78830986430353,2405591),(93985966380463,181523)]),
  (70000001687773,[(74113087334443,265807),(92466995947483,3731491)]),
  (70000002198283,[(98938018545523,7791761)]),
  (70000004240323,[(97765522060363,201923),(97830131695453,7355221)]),
  (70000004750833,[(77627181387913,3944387)]),
  (70000005801883,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_R199 : List (ℕ × List (ℕ × ℕ)) := [
  (70000006822903,[(75138107210323,2215673)]),
  (70000007333413,[]),
  (70000009375453,[(98470568562523,2819137)]),
  (70000000186273,[(88152504436153,2791183),(97031901352543,3208883)]),
  (70000000696783,[(76325876623153,17650603),(79356457466443,117839)]),
  (70000002228313,[]),
  (70000003249333,[(93035719432813,2012027)]),
  (70000003759843,[(70291460044963,814367),(71972503619173,212419),(83953667403763,246317),(92744574048283,8040449)]),
  (70000005381463,[(92134222676653,178307)]),
  (70000005891973,[(76464053902393,7209239),(78424952932483,5226077)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_R200 : List (ℕ × List (ℕ × ℕ)) := [
  (70000006402483,[]),
  (70000007934013,[(74489587048033,214691),(83707803835813,235397)]),
  (70000008955033,[]),
  (70000009465543,[(90356593673503,449663),(91188264493483,10138813)]),
  (70000001807893,[(70583661254263,104239),(77278765580173,3354191)]),
  (70000002828913,[]),
  (70000003339423,[]),
  (70000005952033,[]),
  (70000006462543,[]),
  (70000006973053,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_R201 : List (ℕ × List (ℕ × ℕ)) := [
  (70000008504583,[]),
  (70000009525603,[(81847142993773,9778891)]),
  (70000000336423,[(91893839914033,975017),(94778333726233,160841)]),
  (70000002378463,[(84605029304953,130651)]),
  (70000003399483,[(74615882176993,162517),(75085667262763,8989553)]),
  (70000003909993,[(89869479385843,133319)]),
  (70000005120433,[]),
  (70000007162473,[]),
  (70000008183493,[(98919527221903,124543)]),
  (70000008694003,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_R202 : List (ℕ × List (ℕ × ℕ)) := [
  (70000001036353,[(87917636992573,268487)]),
  (70000001546863,[]),
  (70000002057373,[(86288458681813,2361823)]),
  (70000003588903,[(75385193879383,797389),(89342349411703,304391)]),
  (70000004609923,[]),
  (70000005180493,[]),
  (70000005691003,[(95608234857523,10745039)]),
  (70000007733043,[]),
  (70000008754063,[(75555205511173,100523)]),
  (70000009264573,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_R203 : List (ℕ × List (ℕ × ℕ)) := [
  (70000001606923,[(89771432616253,266297)]),
  (70000002117433,[(84983821337803,8436287)]),
  (70000002627943,[(98448630815923,29181023)]),
  (70000004159473,[]),
  (70000006742053,[(89002281433453,836351),(94903601928523,2963501)]),
  (70000007252563,[(73253283278563,1144379)]),
  (70000007763073,[(78726556964443,23878597),(83414591735863,208721),(99176384292373,1766041)]),
  (70000009294603,[]),
  (70000000615933,[]),
  (70000001126443,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_R204 : List (ℕ × List (ℕ × ℕ)) := [
  (70000003168483,[(96696343559203,286163)]),
  (70000004189503,[(76787371966693,1359247),(80399148535093,8125723)]),
  (70000004700013,[]),
  (70000005270583,[(80540464399783,3030739)]),
  (70000007312623,[(92044308481513,3931393)]),
  (70000007823133,[(74761740839173,1402169)]),
  (70000008333643,[(71074142304553,1965389)]),
  (70000000165483,[]),
  (70000001186503,[]),
  (70000001697013,[(80499217744333,5077517)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_R205 : List (ℕ × List (ℕ × ℕ)) := [
  (70000003739053,[]),
  (70000004760073,[]),
  (70000005300613,[]),
  (70000006321633,[(71988530068843,230077)]),
  (70000006832143,[]),
  (70000008874183,[]),
  (70000000195513,[(87610796158273,386051)]),
  (70000000706023,[(70962821034493,439421)]),
  (70000002748063,[]),
  (70000003258573,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_R206 : List (ℕ × List (ℕ × ℕ)) := [
  (70000003769083,[]),
  (70000005330643,[(79984546126873,788267)]),
  (70000005841153,[]),
  (70000007883193,[(76778723536903,463711)]),
  (70000008393703,[(88506890817733,4831367),(89489934999853,203761)]),
  (70000008904213,[]),
  (70000000736053,[(81450785471443,4412497)]),
  (70000001757073,[]),
  (70000002267583,[]),
  (70000004309623,[(70981457742583,4478899)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_R207 : List (ℕ × List (ℕ × ℕ)) := [
  (70000006441753,[]),
  (70000007462773,[]),
  (70000007973283,[]),
  (70000000315633,[]),
  (70000001336653,[(91745949740833,9616987)]),
  (70000001847163,[(81965617028683,1472743)]),
  (70000003889203,[(80520927842743,12211057)]),
  (70000004399713,[]),
  (70000004910223,[]),
  (70000005480793,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_R208 : List (ℕ × List (ℕ × ℕ)) := [
  (70000007012323,[]),
  (70000008033343,[(93243375180343,2669057)]),
  (70000008543853,[(74390437426693,39333559),(87136800055693,2727209),(97558049994793,2978923)]),
  (70000000886203,[]),
  (70000001907223,[]),
  (70000002417733,[(75088323996073,1088959),(82129241669863,5207963)]),
  (70000004459773,[]),
  (70000004970283,[]),
  (70000005074233,[(74168951235613,1522811)]),
  (70000005584743,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_R209 : List (ℕ × List (ℕ × ℕ)) := [
  (70000006095253,[(93647035541293,184441)]),
  (70000007626783,[]),
  (70000008647803,[(92080479960703,9639389)]),
  (70000009158313,[(74604665394493,1914791),(83000784956323,4010569),(98978143423393,3831733)]),
  (70000001500663,[(77416335976213,24227821)]),
  (70000002521683,[]),
  (70000003032193,[]),
  (70000006635793,[]),
  (70000007656813,[]),
  (70000008167323,[(82204749806413,7492307),(83756913599593,6094069),(98680517144443,121559)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_R210 : List (ℕ × List (ℕ × ℕ)) := [
  (70000000509673,[]),
  (70000001020183,[]),
  (70000001530693,[]),
  (70000003062223,[]),
  (70000004083243,[]),
  (70000004593753,[]),
  (70000005644803,[]),
  (70000006155313,[(89862633650023,3116837)]),
  (70000006665823,[]),
  (70000008197353,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_R211 : List (ℕ × List (ℕ × ℕ)) := [
  (70000009218373,[(76627157516143,1003433),(87856149139993,15124091),(98074248771733,284149)]),
  (70000000029193,[(83401499120173,2509993)]),
  (70000002071233,[(81271779027673,9497627)]),
  (70000003092253,[(72156011386693,4064693)]),
  (70000003602763,[(73896747363673,184463),(86364243905173,128659)]),
  (70000005224383,[(76377202210543,207877)]),
  (70000005734893,[]),
  (70000007776933,[(88643520034303,108233)]),
  (70000008797953,[(76721835769813,327983),(91683433000393,3407683)]),
  (70000009308463,[(77058929606893,185027),(95089217762773,343061)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_R212 : List (ℕ × List (ℕ × ℕ)) := [
  (70000001650813,[(98185428750643,11984549)]),
  (70000002161323,[(91285525680583,757553)]),
  (70000002671833,[]),
  (70000004203363,[]),
  (70000005794953,[(71833363601233,618407),(74154722511103,16651181)]),
  (70000006305463,[]),
  (70000008347503,[]),
  (70000009368523,[]),
  (70000000179343,[(78341015802283,10944949),(94761320312893,602201)]),
  (70000002221383,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_R213 : List (ℕ × List (ℕ × ℕ)) := [
  (70000002731893,[(84796210548283,8632187)]),
  (70000003242403,[(83855040438403,8376029)]),
  (70000004773933,[(75788091087943,4200103)]),
  (70000005945103,[(78557693243263,5840291)]),
  (70000006455613,[(99340424142193,15542453)]),
  (70000008497653,[(90111180848923,103471)]),
  (70000009008163,[(88374607059973,159293)]),
  (70000009518673,[(95601710793823,30596941)]),
  (70000001350513,[(73380964095673,639599)]),
  (70000002371533,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_R214 : List (ℕ × List (ℕ × ℕ)) := [
  (70000002882043,[(97951977842953,13837639),(99408260200483,17748349)]),
  (70000004924083,[]),
  (70000005494653,[]),
  (70000006515673,[(75379561286263,4909349),(82585393089433,2516993)]),
  (70000007026183,[]),
  (70000009068223,[(95692208451073,11408053)]),
  (70000009578733,[(81352711048843,137927)]),
  (70000000389553,[]),
  (70000001921083,[(83873846815993,307409),(85552067780413,212479)]),
  (70000002942103,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_R215 : List (ℕ × List (ℕ × ℕ)) := [
  (70000003452613,[(73621256618143,15858847)]),
  (70000005524683,[]),
  (70000007056213,[(97345091813203,878197)]),
  (70000008077233,[]),
  (70000008587743,[]),
  (70000000930093,[(80783379095653,763111),(97541504409583,430007)]),
  (70000001951113,[(71209078009303,499669),(89147422803673,2952749)]),
  (70000002461623,[]),
  (70000004503663,[(79653329985463,5007553)]),
  (70000005014173,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_R216 : List (ℕ × List (ℕ × ℕ)) := [
  (70000005019969,[(83370542700469,27749717)]),
  (70000005530479,[]),
  (70000006040989,[]),
  (70000007572519,[(86679545998069,354097)]),
  (70000008593539,[(72486921812329,238201),(79369686040669,2270687)]),
  (70000009104049,[]),
  (70000001446399,[(73683090135679,1729687)]),
  (70000002467419,[]),
  (70000002977929,[(82054506118609,374291)]),
  (70000006581529,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_R217 : List (ℕ × List (ℕ × ℕ)) := [
  (70000007602549,[]),
  (70000008113059,[]),
  (70000000455409,[]),
  (70000000965919,[]),
  (70000001476429,[(82285114746859,11872547)]),
  (70000003007959,[]),
  (70000004028979,[(87890500252579,335669)]),
  (70000004539489,[(70904364836329,788267)]),
  (70000005590539,[(95556535409359,220859),(96888952725589,21022715107)]),
  (70000006101049,[(74239342912759,3662987),(96879680332459,2953523)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_R218 : List (ℕ × List (ℕ × ℕ)) := [
  (70000006611559,[(80232907970239,2582353)]),
  (70000008143089,[]),
  (70000009164109,[]),
  (70000009674619,[(87123687205579,1339487)]),
  (70000002016969,[]),
  (70000003037989,[(99702762344209,7267669)]),
  (70000003548499,[(79686259477849,15863473)]),
  (70000005170119,[]),
  (70000005680629,[]),
  (70000007722669,[(90542282795989,2736067)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_R219 : List (ℕ × List (ℕ × ℕ)) := [
  (70000008743689,[(83929549258579,1201261)]),
  (70000009254199,[]),
  (70000001596549,[]),
  (70000002107059,[]),
  (70000002617569,[]),
  (70000004149099,[(75606027281809,295439)]),
  (70000005740689,[]),
  (70000006251199,[]),
  (70000008293239,[(80231018212369,233881),(96883213211809,10643167)]),
  (70000009314259,[(96193217084989,9145127),(99012470782249,2136163),(99278038594759,2400773)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_R220 : List (ℕ × List (ℕ × ℕ)) := [
  (70000000125079,[(89105217626449,11149231)]),
  (70000002167119,[(95489196737959,10423939)]),
  (70000002677629,[]),
  (70000003188139,[]),
  (70000004719669,[]),
  (70000005890839,[(77475042890269,3485701)]),
  (70000006401349,[]),
  (70000008443389,[(77740244667109,1704943),(89740313147509,9510427)]),
  (70000008953899,[]),
  (70000009464409,[(97361118109279,112247)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_R221 : List (ℕ × List (ℕ × ℕ)) := [
  (70000001296249,[(95567782755469,1224089)]),
  (70000002317269,[(73508913673219,5966693),(78794672441509,1130053),(91738326765109,852833)]),
  (70000002827779,[]),
  (70000004869819,[]),
  (70000005440389,[(83108961880969,7315939),(84689623363369,415759)]),
  (70000006461409,[(80240851866199,3126901)]),
  (70000006971919,[]),
  (70000009013959,[]),
  (70000009524469,[(84149083123129,1864939),(84704768663539,1800949)]),
  (70000000335289,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_R222 : List (ℕ × List (ℕ × ℕ)) := [
  (70000001866819,[]),
  (70000002887839,[(96526627802629,143063)]),
  (70000003398349,[]),
  (70000005470419,[]),
  (70000007001949,[(88626370207399,9056683)]),
  (70000008022969,[]),
  (70000008533479,[(92736702673639,19485239)]),
  (70000000875829,[(70017043231159,126307)]),
  (70000001896849,[(81501244419619,4890143)]),
  (70000002407359,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_R223 : List (ℕ × List (ℕ × ℕ)) := [
  (70000004449399,[]),
  (70000004959909,[(73772903078899,1545371),(96773603381479,901333)]),
  (70000006054849,[]),
  (70000007075869,[]),
  (70000007586379,[(74341462734409,703957)]),
  (70000009628419,[]),
  (70000000439239,[]),
  (70000000949749,[(80689971100609,200201)]),
  (70000002481279,[(87019893329239,142607)]),
  (70000003502299,[(92658130153459,129589)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_R224 : List (ℕ × List (ℕ × ℕ)) := [
  (70000004012809,[(78204321904579,154943)]),
  (70000006204999,[(70441351799689,148861),(71097438831289,690511)]),
  (70000006715509,[]),
  (70000007226019,[(82120701051259,2882491),(87149660526799,195089)]),
  (70000008757549,[(82395902187469,2418001)]),
  (70000000078879,[]),
  (70000000589389,[(73161042263179,214297)]),
  (70000002631429,[]),
  (70000003652449,[(97359424551259,2452487)]),
  (70000004162959,[(79813025340919,10135283),(99223307792479,1217023)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_R225 : List (ℕ × List (ℕ × ℕ)) := [
  (70000006775569,[(75106476473899,4817867)]),
  (70000007286079,[]),
  (70000007796589,[]),
  (70000009328119,[(91294388664349,1471447)]),
  (70000000649449,[]),
  (70000001159959,[(92341539629209,272407),(97882953126829,63284581)]),
  (70000003201999,[]),
  (70000004223019,[]),
  (70000004733529,[]),
  (70000005784579,[(92317401725419,2025349)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_R226 : List (ℕ × List (ℕ × ℕ)) := [
  (70000006295089,[(70111009547449,488513),(93067838152159,322057)]),
  (70000008337129,[(72601203303499,2662757)]),
  (70000009358149,[]),
  (70000000168969,[(81521912731129,216967),(94308587271769,11561461)]),
  (70000002211009,[(77050968763639,796673)]),
  (70000002721519,[]),
  (70000003232029,[(83010178029649,657017)]),
  (70000004763559,[(80253556762249,285667)]),
  (70000005334129,[]),
  (70000006355149,[(81372563090689,2003861)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_R227 : List (ℕ × List (ℕ × ℕ)) := [
  (70000006865659,[]),
  (70000008907699,[(73525545532309,6572131),(78781749345169,889439)]),
  (70000000229029,[(70780699178059,11591227),(74441042094289,6406847),(99961013781499,18021791)]),
  (70000000739539,[]),
  (70000002781579,[(73484868606019,3028699)]),
  (70000003292089,[(71057744786899,565919),(79128323352949,687917)]),
  (70000003802599,[(93686084200579,277859)]),
  (70000005364159,[(90851603551579,362801)]),
  (70000005874669,[(93044897964889,1532929)]),
  (70000007916709,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_R228 : List (ℕ × List (ℕ × ℕ)) := [
  (70000008427219,[]),
  (70000008937729,[(94390257730639,1424989)]),
  (70000000769569,[]),
  (70000001790589,[]),
  (70000002301099,[]),
  (70000004343139,[(76862767810699,2323379)]),
  (70000005904699,[]),
  (70000006925719,[]),
  (70000007436229,[(72594790907509,124823),(77070431566999,131437)]),
  (70000009478269,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_R229 : List (ℕ × List (ℕ × ℕ)) := [
  (70000000799599,[(83550128240449,674083)]),
  (70000001310109,[(92313750167509,615731)]),
  (70000003352149,[(75996991889689,3070117)]),
  (70000003862659,[]),
  (70000004373169,[]),
  (70000005484279,[(91795364109319,2036269)]),
  (70000006505299,[(72896033248909,755791)]),
  (70000007015809,[]),
  (70000009057849,[(90364799203549,1734989),(99559115955169,1870327)]),
  (70000009568359,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_R230 : List (ℕ × List (ℕ × ℕ)) := [
  (70000000379179,[]),
  (70000001910709,[]),
  (70000002931729,[]),
  (70000003442239,[(76426028667859,1275173)]),
  (70000005066169,[(90300961551979,104579),(94087739927359,404879053),(96461913649279,1786639)]),
  (70000007108209,[]),
  (70000008129229,[]),
  (70000008639739,[(77958187198069,11150291)]),
  (70000000982089,[(91969983126199,34881997)]),
  (70000001492599,[(78735949693579,7873093),(98016595788289,13016923)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_R231 : List (ℕ × List (ℕ × ℕ)) := [
  (70000002003109,[(74111739392869,5473001)]),
  (70000003534639,[(70987160385319,386249)]),
  (70000004555659,[(77756322865399,665617),(91079826749089,1103293),(93883328149789,13203913)]),
  (70000005126229,[]),
  (70000005636739,[]),
  (70000007678779,[]),
  (70000008699799,[(93516810107899,534659)]),
  (70000009210309,[(78395042406859,123457)]),
  (70000001552659,[(72341215727959,6339349)]),
  (70000002063169,[(92433571191139,10693477)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_R232 : List (ℕ × List (ℕ × ℕ)) := [
  (70000002573679,[(87092776892299,23149837),(91657354009399,20862119)]),
  (70000004105209,[(75171325930879,208433),(84369541957879,12517969),(92118556401049,657431)]),
  (70000006687789,[(73700758512559,1212683),(78280496245129,637271)]),
  (70000007198299,[(76906642363729,5035777)]),
  (70000007708809,[(90546220856269,103573)]),
  (70000009240339,[]),
  (70000000561669,[(88916985878899,49547963),(94436516875879,499151)]),
  (70000001072179,[]),
  (70000003114219,[(85469282119399,494783)]),
  (70000004135239,[(93559755770659,1214767)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_R233 : List (ℕ × List (ℕ × ℕ)) := [
  (70000004645749,[(86864322165799,4287781)]),
  (70000005216319,[]),
  (70000007258359,[(97823170336069,143243)]),
  (70000007768869,[(83858488354819,2749207)]),
  (70000008279379,[]),
  (70000000111219,[]),
  (70000001132239,[(91254146154349,7252187)]),
  (70000001642749,[(83171899371739,9329129)]),
  (70000003684789,[]),
  (70000004705809,[(85536861451219,329629)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_R234 : List (ℕ × List (ℕ × ℕ)) := [
  (70000005246349,[(93505390119319,4045313)]),
  (70000006267369,[]),
  (70000006777879,[]),
  (70000008819919,[]),
  (70000000141249,[(73510541045119,17503991)]),
  (70000000651759,[]),
  (70000002693799,[]),
  (70000003204309,[(82245871528999,21977383)]),
  (70000003714819,[]),
  (70000005276379,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_R235 : List (ℕ × List (ℕ × ℕ)) := [
  (70000005786889,[(90086085040129,2254159)]),
  (70000007828929,[]),
  (70000008339439,[(77839132902709,4022611)]),
  (70000008849949,[(78448758929719,1487593)]),
  (70000000681789,[(71916843719899,853159)]),
  (70000001702809,[(91251324115129,349399),(98841244242919,13748099)]),
  (70000002213319,[(77681293420909,131317)]),
  (70000004255359,[]),
  (70000006387489,[]),
  (70000007408509,[(76474686279169,2654021),(91446681577429,1249099)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_R236 : List (ℕ × List (ℕ × ℕ)) := [
  (70000007919019,[(71200383355279,8311591)]),
  (70000000261369,[(84136667956519,1127297)]),
  (70000001282389,[(72649558903099,459817)]),
  (70000001792899,[]),
  (70000003834939,[(79420439759839,10614193),(92709577641859,1511651)]),
  (70000004345449,[]),
  (70000004855959,[]),
  (70000005426529,[]),
  (70000006958059,[]),
  (70000007979079,[(83198832047509,7860361)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_R237 : List (ℕ × List (ℕ × ℕ)) := [
  (70000008489589,[(74848708926169,340559),(77318725284979,426773),(85223710743349,1534843)]),
  (70000000831939,[(90837747862039,11895791)]),
  (70000001852959,[]),
  (70000002363469,[(74731734238339,876371),(76853104939789,36973873),(92034080059099,552703)]),
  (70000004405509,[(81765631378609,235723),(99486062937439,102481)]),
  (70000004916019,[]),
  (70000005038449,[]),
  (70000005548959,[(92340835940839,355499)]),
  (70000007590999,[(85348088969629,4479793)]),
  (70000008612019,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_R238 : List (ℕ × List (ℕ × ℕ)) := [
  (70000009122529,[(89202931601269,532267)]),
  (70000001464879,[(79041218309539,4237433),(89968045190509,488861)]),
  (70000001975389,[]),
  (70000002485899,[]),
  (70000004017429,[(90732703404829,1922749),(96283690496479,225569)]),
  (70000005609019,[]),
  (70000006119529,[(77390238729289,5410703),(88856930956279,2212831)]),
  (70000008161569,[]),
  (70000009182589,[(77952717115759,9527347),(78276162978499,1568867),(84593027892859,397013),(89756735461879,152459)]),
  (70000009693099,[(75861833050489,1878319)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_R239 : List (ℕ × List (ℕ × ℕ)) := [
  (70000002035449,[]),
  (70000002545959,[]),
  (70000003056469,[]),
  (70000004587999,[]),
  (70000005128539,[]),
  (70000007170579,[(80520872925979,9304591)]),
  (70000007681089,[]),
  (70000008191599,[]),
  (70000000023439,[]),
  (70000001044459,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_R240 : List (ℕ × List (ℕ × ℕ)) := [
  (70000001554969,[]),
  (70000003597009,[]),
  (70000004618029,[(89223849328099,13633223)]),
  (70000005158569,[]),
  (70000006179589,[(76667573085589,261971)]),
  (70000006690099,[]),
  (70000008732139,[]),
  (70000000053469,[]),
  (70000000563979,[]),
  (70000002606019,[(71987983170589,3158879),(90694262121949,1610887)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_R241 : List (ℕ × List (ℕ × ℕ)) := [
  (70000003116529,[(76317847699579,13106413),(80158818242989,368227),(88294733920879,2754883)]),
  (70000003627039,[]),
  (70000005759169,[]),
  (70000006269679,[(70162543975009,344291)]),
  (70000008311719,[]),
  (70000008822229,[]),
  (70000009332739,[]),
  (70000001164579,[]),
  (70000002185599,[(84152596771729,8158511)]),
  (70000002696109,[(85334514208429,516521)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_R242 : List (ℕ × List (ℕ × ℕ)) := [
  (70000004738149,[(80105781959689,101581),(99047123198509,592261)]),
  (70000005308719,[(84815088721849,299479)]),
  (70000006329739,[(79245120357889,481021)]),
  (70000006840249,[]),
  (70000008882289,[]),
  (70000009392799,[]),
  (70000000203619,[]),
  (70000001735149,[]),
  (70000002756169,[]),
  (70000003266679,[(82010401916929,398549)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_R243 : List (ℕ × List (ℕ × ℕ)) := [
  (70000005458869,[(73671755210539,382391),(74866824916369,119057)]),
  (70000005969379,[(89684081570569,166609)]),
  (70000006479889,[(81759891236509,870301)]),
  (70000008011419,[]),
  (70000009032439,[]),
  (70000009542949,[(98964273251329,5412793)]),
  (70000001885299,[(78881299940929,111533),(86033667052819,823651)]),
  (70000002906319,[(79787960085319,1121377),(98179804185949,4202827)]),
  (70000003416829,[]),
  (70000006029439,[(70878468153979,917101)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_R244 : List (ℕ × List (ℕ × ℕ)) := [
  (70000006539949,[]),
  (70000007050459,[]),
  (70000008581989,[(84387131972629,9740389)]),
  (70000009603009,[(89721913995199,2676269)]),
  (70000000413829,[(85842717484009,668903),(86193574670689,1247959),(91715802181489,52304129)]),
  (70000002455869,[(73117220930239,325691)]),
  (70000003476889,[(93570628464799,4554083)]),
  (70000003987399,[]),
  (70000005040759,[(94420536265849,1266277)]),
  (70000007082799,[(85562112121279,2040457)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_R245 : List (ℕ × List (ℕ × ℕ)) := [
  (70000007593309,[]),
  (70000008103819,[]),
  (70000009635349,[]),
  (70000000956679,[]),
  (70000001467189,[(76100582693929,8062909),(98829778973719,1371103)]),
  (70000003509229,[(81531838854259,327337),(92542315861789,197573)]),
  (70000004530249,[]),
  (70000005641359,[]),
  (70000006662379,[]),
  (70000007172889,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_R246 : List (ℕ × List (ℕ × ℕ)) := [
  (70000009214929,[(90918195774199,1868837)]),
  (70000000536259,[]),
  (70000001046769,[(74206058222089,8862013),(75976300145539,1632637)]),
  (70000003088809,[(79308911978089,391861)]),
  (70000003599319,[(97840073236699,668609)]),
  (70000004109829,[]),
  (70000006211929,[]),
  (70000007232949,[(75366205530409,1625717),(93474779884279,596027)]),
  (70000007743459,[]),
  (70000000085809,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_R247 : List (ℕ × List (ℕ × ℕ)) := [
  (70000001106829,[(72405514527139,4309927),(83244985999969,277223),(90778279337539,2111419)]),
  (70000001617339,[(99300194689489,101807)]),
  (70000003659379,[(85120995895729,530329),(85138086749509,3743863),(92319223141939,1054523)]),
  (70000004169889,[(74533852669069,150889),(79555896265639,649151),(93357313575319,423061)]),
  (70000004680399,[]),
  (70000006362079,[(82727202403639,8608673)]),
  (70000007383099,[(91170628374619,6198239)]),
  (70000007893609,[]),
  (70000000235959,[(89421932015209,3928621)]),
  (70000000746469,[(86197959263209,4161823)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_R248 : List (ℕ × List (ℕ × ℕ)) := [
  (70000001256979,[]),
  (70000002788509,[(71649473871769,1089401)]),
  (70000003809529,[(71535532634359,104147)]),
  (70000004320039,[]),
  (70000006932649,[]),
  (70000007953669,[(85435716331759,24359399),(88668225321469,302587)]),
  (70000008464179,[(85170401221699,196187),(98866567195189,4248743)]),
  (70000000806529,[(77026970326099,1602761),(98988116052619,7426091)]),
  (70000001317039,[(76064897384269,982063)]),
  (70000001827549,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_R249 : List (ℕ × List (ℕ × ℕ)) := [
  (70000003359079,[(77842377318499,432241),(97198836190249,117499)]),
  (70000004380099,[]),
  (70000004890609,[]),
  (70000005941659,[(94997668721749,1051643)]),
  (70000006452169,[(74509072243399,10464281)]),
  (70000006962679,[]),
  (70000008494209,[(99400030775839,2433467)]),
  (70000009515229,[(90559569436129,174067),(91294456749289,13497041)]),
  (70000000326049,[(76650680071759,6103703),(84240571100479,129581),(93417156818779,222023)]),
  (70000002368089,[(80054080241929,164893),(92285486328829,22792373)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_R250 : List (ℕ × List (ℕ × ℕ)) := [
  (70000003389109,[(91311686972299,2920031)]),
  (70000003899619,[(85923296294629,4689187)]),
  (70000006512229,[]),
  (70000007022739,[]),
  (70000007533249,[(92268138748579,585601)]),
  (70000009064779,[(76727927441959,103099),(94463432319049,575063),(99254089810669,909301)]),
  (70000000386109,[]),
  (70000000896619,[]),
  (70000002938659,[]),
  (70000003959679,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_R251 : List (ℕ × List (ℕ × ℕ)) := [
  (70000004470189,[(75339111533479,1004551)]),
  (70000005521239,[(91331612267689,7583753)]),
  (70000006031749,[(76073796714709,9847001),(77991910412209,2779211557),(99759363029119,493457)]),
  (70000008073789,[(82169607736009,665299),(94130052982759,160751),(96117044178949,2461001)]),
  (70000009094809,[(83411566764319,809177),(89808929405989,3800579)]),
  (70000009605319,[(89299511897389,876677)]),
  (70000001947669,[]),
  (70000002458179,[(89269784900089,133649)]),
  (70000002968689,[]),
  (70000004500219,[(94748860532119,70743839)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_R252 : List (ℕ × List (ℕ × ℕ)) := [
  (70000005530689,[(95626179123709,1179853),(97078019023219,132491)]),
  (70000006041199,[(81367150349719,359267)]),
  (70000006551709,[(73791091589449,208409),(84565478142379,3388997)]),
  (70000008083239,[(72322191466759,4541891),(78759642927199,955319)]),
  (70000009104259,[(85474438644829,161779)]),
  (70000009614769,[(95545287793189,13053917)]),
  (70000001957119,[(85350129970339,5944921),(91606982902669,4455167),(97324077185569,7679963)]),
  (70000002978139,[]),
  (70000003488649,[]),
  (70000006101259,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_R253 : List (ℕ × List (ℕ × ℕ)) := [
  (70000006611769,[]),
  (70000007122279,[(98441874626329,5318237)]),
  (70000008653809,[]),
  (70000009674829,[(78173763843409,123737),(98842299781459,2592287)]),
  (70000000485649,[]),
  (70000002527689,[(80357506104109,1019357)]),
  (70000003548709,[]),
  (70000004059219,[]),
  (70000005230389,[(71423308641919,3062089)]),
  (70000006251409,[(81419751978799,1145387)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_R254 : List (ℕ × List (ℕ × ℕ)) := [
  (70000006761919,[]),
  (70000008803959,[(75128137910059,1127183)]),
  (70000000125289,[(73261646983759,19162453),(83707398339799,2700839)]),
  (70000000635799,[]),
  (70000002677839,[(78585809377309,174943)]),
  (70000003188349,[]),
  (70000003698859,[]),
  (70000005800959,[]),
  (70000006821979,[]),
  (70000007332489,[(73090386764629,1067597)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_R255 : List (ℕ × List (ℕ × ℕ)) := [
  (70000009374529,[(94336240593829,347707)]),
  (70000000695859,[]),
  (70000001206369,[(73931683250659,537197),(75515206141609,1808567)]),
  (70000003248409,[]),
  (70000003758919,[(89396842440139,15928807),(93708218849479,1434791)]),
  (70000004269429,[(89714168308999,885371)]),
  (70000005830989,[(80300853518119,151687),(94797622204519,101503)]),
  (70000006341499,[(95669770341379,240271)]),
  (70000008383539,[]),
  (70000008894049,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_R256 : List (ℕ × List (ℕ × ℕ)) := [
  (70000009404559,[(88751003926819,1278659)]),
  (70000001236399,[(82240806322909,8213059),(97829866799899,584699)]),
  (70000002257419,[]),
  (70000002767929,[]),
  (70000004809969,[(71621278894399,126613),(99590897591419,230819)]),
  (70000005380539,[(87221378189179,8354113)]),
  (70000006401559,[(81338090438839,1884791)]),
  (70000006912069,[]),
  (70000008954109,[(95536625309359,354091)]),
  (70000009464619,[(76626061697419,1982443),(82003075149229,27228959)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_R257 : List (ℕ × List (ℕ × ℕ)) := [
  (70000000275439,[]),
  (70000001806969,[(70544144716279,24810479),(80109367913809,137957),(90828999716689,39257717)]),
  (70000002827989,[]),
  (70000003338499,[]),
  (70000005410569,[(71237821650229,4670051),(82056526086769,1393027),(82537320320689,140983)]),
  (70000006942099,[]),
  (70000007963119,[(92949135013969,3995471)]),
  (70000008473629,[(79420434698839,123631),(91711299885439,285191)]),
  (70000000815979,[]),
  (70000001836999,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_R258 : List (ℕ × List (ℕ × ℕ)) := [
  (70000002347509,[(72491930306029,124181),(84230175054259,175709)]),
  (70000004389549,[]),
  (70000004900059,[]),
  (70000005951109,[]),
  (70000006972129,[(77776937123119,6439681)]),
  (70000007482639,[(81599653360459,12964499)]),
  (70000009524679,[(70026683672179,3981911)]),
  (70000000335499,[]),
  (70000000846009,[]),
  (70000002377539,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_R259 : List (ℕ × List (ℕ × ℕ)) := [
  (70000003398559,[]),
  (70000003909069,[(98403547937929,243589)]),
  (70000005112579,[(89598568246729,117071)]),
  (70000007154619,[(85785437855659,433759)]),
  (70000007665129,[(73617448852489,208277)]),
  (70000008175639,[(74611046807839,1862221)]),
  (70000000007479,[(86066217334639,126079),(88818902059429,304631)]),
  (70000001028499,[(94409620102339,1847777)]),
  (70000001539009,[]),
  (70000003581049,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_R260 : List (ℕ × List (ℕ × ℕ)) := [
  (70000004602069,[]),
  (70000005172639,[(73468003236169,119611),(82197530242369,640891),(98259528204379,124121)]),
  (70000005683149,[]),
  (70000007725189,[(81454391045569,1382663)]),
  (70000008235699,[]),
  (70000008746209,[(96802483144909,2183107)]),
  (70000000578049,[(95041457458489,1052413)]),
  (70000001599069,[(70745510072779,3075797)]),
  (70000002109579,[(85687514440069,289543)]),
  (70000004151619,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_R261 : List (ℕ × List (ℕ × ℕ)) := [
  (70000005713179,[]),
  (70000006734199,[]),
  (70000007244709,[]),
  (70000009286749,[]),
  (70000000608079,[]),
  (70000001118589,[(96001116228559,559001)]),
  (70000003160629,[]),
  (70000003671139,[]),
  (70000004181649,[(87383972893759,344821)]),
  (70000006283749,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_R262 : List (ℕ × List (ℕ × ℕ)) := [
  (70000007304769,[(75760818090499,947383),(77258838214099,146093)]),
  (70000007815279,[(94820699751319,113147)]),
  (70000000157629,[]),
  (70000001178649,[]),
  (70000001689159,[(99464672404639,1042861999)]),
  (70000003731199,[]),
  (70000004241709,[]),
  (70000004752219,[]),
  (70000005292759,[(86102955345949,2402483)]),
  (70000006313779,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_R263 : List (ℕ × List (ℕ × ℕ)) := [
  (70000006824289,[(83860097558779,55809953)]),
  (70000008866329,[(84939587800609,172259)]),
  (70000009376839,[(71101855362079,182899)]),
  (70000000187659,[]),
  (70000001719189,[(79478112000829,231131)]),
  (70000002740209,[(73553018586589,762479)]),
  (70000003250719,[(95345506613899,3067817)]),
  (70000005322789,[(84604421168809,4972379)]),
  (70000006854319,[]),
  (70000007875339,[(89163045228799,702881)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_R264 : List (ℕ × List (ℕ × ℕ)) := [
  (70000008385849,[(88270169875429,577069),(89415722663809,31717849),(99821617993639,1167841)]),
  (70000000728199,[]),
  (70000001749219,[]),
  (70000002259729,[]),
  (70000004301769,[]),
  (70000004812279,[(91299699578629,5674847)]),
  (70000006433899,[(88907030169499,604202477),(92577829351549,104551)]),
  (70000007454919,[]),
  (70000007965429,[(87309444259579,419821)]),
  (70000000307779,[(99515099711569,8875249)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_R265 : List (ℕ × List (ℕ × ℕ)) := [
  (70000000818289,[(72779175396469,1023263)]),
  (70000001328799,[(79293633206329,105899),(82638581002519,471439)]),
  (70000002860329,[]),
  (70000003881349,[]),
  (70000004391859,[]),
  (70000007004469,[(81212586752839,1321447)]),
  (70000008025489,[]),
  (70000008535999,[]),
  (70000000878349,[(80757335376259,3087653)]),
  (70000001388859,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_R266 : List (ℕ × List (ℕ × ℕ)) := [
  (70000001899369,[(91591327545259,2225177)]),
  (70000003430899,[]),
  (70000004451919,[(71121075222739,334987),(73223832219079,3848237)]),
  (70000004962429,[(97253000862559,817127)]),
  (70000005054829,[]),
  (70000006075849,[(98830879647349,13955593)]),
  (70000006586359,[(78130597134439,127669)]),
  (70000008628399,[(77972785220179,1705433)]),
  (70000009649419,[]),
  (70000000460239,[(92534698556149,7668889)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_R267 : List (ℕ × List (ℕ × ℕ)) := [
  (70000002502279,[]),
  (70000003012789,[]),
  (70000003523299,[(90009057538249,110581),(96204986717689,1791343)]),
  (70000005084859,[]),
  (70000005595369,[(73693375956049,1310693),(90828838610359,645583)]),
  (70000007637409,[]),
  (70000008147919,[(87502235480509,524081)]),
  (70000008658429,[(88171398204739,325652279),(98060028466249,167413)]),
  (70000000490269,[(83988961306099,748091),(89617555617439,4308727),(97961781837769,151693)]),
  (70000001511289,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_R268 : List (ℕ × List (ℕ × ℕ)) := [
  (70000002021799,[]),
  (70000004063839,[]),
  (70000005655429,[]),
  (70000006165939,[]),
  (70000008207979,[(77248247055829,2958239),(96086432091499,23963581)]),
  (70000008718489,[]),
  (70000009228999,[]),
  (70000001060839,[(80669223574789,8306681)]),
  (70000002081859,[(89216067640549,921293)]),
  (70000002592369,[(71236470575119,498833)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_R269 : List (ℕ × List (ℕ × ℕ)) := [
  (70000004634409,[]),
  (70000006195969,[]),
  (70000007216989,[(75286832951179,1375597),(82256671296649,2858959)]),
  (70000007727499,[(74678536802719,4068469),(82932585005119,480517),(98161175902639,151769)]),
  (70000000069849,[(80083749295399,424339)]),
  (70000001090869,[]),
  (70000001601379,[]),
  (70000003643419,[]),
  (70000004153929,[]),
  (70000004664439,[(94321938540679,12037637)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_R270 : List (ℕ × List (ℕ × ℕ)) := [
  (70000005204979,[]),
  (70000006225999,[(76796627507449,1988137),(96850717183069,602713)]),
  (70000006736509,[]),
  (70000008778549,[]),
  (70000009289059,[]),
  (70000000099879,[]),
  (70000001631409,[(78221099986879,472691)]),
  (70000002652429,[(92324935252399,5953991)]),
  (70000003162939,[(71401782962359,8224259),(84337202249149,10805131)]),
  (70000005295069,[(80530386446359,866693),(97077970289149,7152031)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_R271 : List (ℕ × List (ℕ × ℕ)) := [
  (70000005805579,[]),
  (70000007337109,[(81212160299119,6946559)]),
  (70000008358129,[(91055581326559,162649)]),
  (70000008868639,[(88480692429979,6803441),(99516223736779,2339423)]),
  (70000001210989,[(73468474559329,7791617),(91332636124579,17157983)]),
  (70000002232009,[(96822671385289,3866183)]),
  (70000002742519,[(89152826322409,1793579)]),
  (70000004784559,[(77138976624559,3937751),(89735673036859,12001733)]),
  (70000005355129,[]),
  (70000005865639,[(73502020741999,663037),(96301190585449,567899)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_R272 : List (ℕ × List (ℕ × ℕ)) := [
  (70000006376149,[(87995443545859,2616637),(93418676020519,680917)]),
  (70000007907679,[]),
  (70000008928699,[(71137384878409,152533)]),
  (70000009439209,[(97389625472989,447451)]),
  (70000001781559,[(80234358093739,1748599)]),
  (70000002802579,[(78045876258199,428851)]),
  (70000003313089,[]),
  (70000005505279,[]),
  (70000006015789,[(83276476102669,21365989)]),
  (70000008057829,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_R273 : List (ℕ × List (ℕ × ℕ)) := [
  (70000009078849,[(83597975390779,5028017),(91456140445519,192347)]),
  (70000009589359,[(73314092971969,22363907),(76983136510129,601039)]),
  (70000001931709,[(89174029033939,411337),(98845027350919,1739399)]),
  (70000002442219,[(99547615206889,207239)]),
  (70000002952729,[(91263585773209,7979969)]),
  (70000004484259,[(76821379374589,15385871)]),
  (70000005537619,[(79005634219669,22650241),(79855346463049,188927)]),
  (70000006558639,[(95021239585429,16065689)]),
  (70000007069149,[(82215786955459,4708387),(93842039082949,198823)]),
  (70000009111189,[(84253286479519,541483),(90997548834349,174257),(99620311352719,1323073)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_R274 : List (ℕ × List (ℕ × ℕ)) := [
  (70000000432519,[]),
  (70000000943029,[]),
  (70000002985069,[(81082112203249,151871)]),
  (70000003495579,[(87157503845569,202339),(93636625174249,2011309)]),
  (70000004006089,[(88571719158079,24870193),(99516344970199,217369)]),
  (70000005567649,[]),
  (70000006078159,[]),
  (70000008120199,[]),
  (70000008630709,[(82025150809759,388471),(97970209309129,3773797)]),
  (70000009141219,[(80656272869329,688777)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_R275 : List (ℕ × List (ℕ × ℕ)) := [
  (70000000973059,[(86813666711929,256603),(97585385850109,5215699)]),
  (70000001994079,[]),
  (70000002504589,[]),
  (70000004546629,[]),
  (70000006108189,[]),
  (70000007129209,[(89478507500539,483251)]),
  (70000007639719,[]),
  (70000009681759,[]),
  (70000001003089,[]),
  (70000001513599,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_R276 : List (ℕ × List (ℕ × ℕ)) := [
  (70000003555639,[]),
  (70000004066149,[(87125893126429,921901)]),
  (70000004576659,[]),
  (70000005687769,[(85199303521489,674131)]),
  (70000006708789,[]),
  (70000007219299,[(86328562362199,5881069)]),
  (70000009261339,[(82883244215929,10288189),(99247756109659,184081)]),
  (70000000072159,[(71450443216309,796819)]),
  (70000000582669,[(93760312708219,1480163)]),
  (70000002114199,[(72384486606589,9303257),(80535582299329,6905869)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_R277 : List (ℕ × List (ℕ × ℕ)) := [
  (70000003135219,[]),
  (70000003645729,[(87738108039739,5827687)]),
  (70000006258339,[(79479532694719,2934509),(89203258526539,3341813)]),
  (70000007279359,[]),
  (70000007789869,[(75476704955809,12449849)]),
  (70000000132219,[(76789269048649,6467653)]),
  (70000000642729,[]),
  (70000001153239,[]),
  (70000002684769,[]),
  (70000003705789,[(88960579429879,26035853),(91942215637429,3955717)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_R278 : List (ℕ × List (ℕ × ℕ)) := [
  (70000004216299,[]),
  (70000006408489,[(82598778554449,228773)]),
  (70000006918999,[]),
  (70000007429509,[(75089192280259,289397)]),
  (70000008961039,[(81372876086659,393257)]),
  (70000000282369,[(76650389037379,147769)]),
  (70000000792879,[]),
  (70000002834919,[(73334872653199,1440983),(73956690680029,8615099),(88051368417169,9424003)]),
  (70000003855939,[]),
  (70000004366449,[(92880816500629,3784063)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_R279 : List (ℕ × List (ℕ × ℕ)) := [
  (70000006979059,[(74494891823509,12839587),(96783760976059,11083199)]),
  (70000007489569,[]),
  (70000008000079,[(93145136686759,48238423)]),
  (70000009531609,[(73694524455709,1156823)]),
  (70000000852939,[(97502560077079,222349)]),
  (70000001363449,[(70270661513209,5649019)]),
  (70000003405489,[]),
  (70000004426509,[(75838858917979,6430597),(98143897453759,14793811)]),
  (70000004937019,[(83625227377849,272989)]),
  (70000005988069,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_R280 : List (ℕ × List (ℕ × ℕ)) := [
  (70000006498579,[]),
  (70000008540619,[(76040946373549,51444863)]),
  (70000009561639,[]),
  (70000000372459,[]),
  (70000002414499,[]),
  (70000002925009,[(99085115071099,645683)]),
  (70000003435519,[]),
  (70000004967049,[]),
  (70000005066379,[]),
  (70000005576889,[(76954596009679,206651)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_R281 : List (ℕ × List (ℕ × ℕ)) := [
  (70000007618929,[(93238330927129,1548493),(95570989975849,397757)]),
  (70000008639949,[(99457938070879,344587)]),
  (70000009150459,[]),
  (70000001492809,[]),
  (70000002003319,[(74763442164799,13153429)]),
  (70000002513829,[(73056559126939,1188727),(74541746560669,1702823),(76755225518359,4597933)]),
  (70000004045359,[(73088889725239,1864483)]),
  (70000006627939,[]),
  (70000007138449,[(79621420640149,138449)]),
  (70000007648959,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_R282 : List (ℕ × List (ℕ × ℕ)) := [
  (70000009180489,[(72403184975509,762791)]),
  (70000000501819,[(93088822488049,61659931)]),
  (70000001012329,[]),
  (70000003054369,[(88616385278809,258847)]),
  (70000004075389,[(73420143868459,529037),(75217816515229,132989)]),
  (70000004585899,[]),
  (70000005636949,[]),
  (70000006147459,[(81654600769129,3671891),(94515914424319,4145419)]),
  (70000008189499,[]),
  (70000009210519,[(73755923172319,9656501)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_R283 : List (ℕ × List (ℕ × ℕ)) := [
  (70000000021339,[(70643826644779,111997),(73568069786599,1716619)]),
  (70000002063379,[]),
  (70000002573889,[]),
  (70000003084399,[(95820189876799,907723),(96720932189269,5627813)]),
  (70000004615929,[]),
  (70000005216529,[]),
  (70000005727039,[(84698052680629,173839)]),
  (70000007769079,[(73302306028339,809719)]),
  (70000008279589,[(80211851611279,4278737),(83116297685809,132361),(91527771856909,1261571)]),
  (70000008790099,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_R284 : List (ℕ × List (ℕ × ℕ)) := [
  (70000000621939,[(71196234290569,1875298091)]),
  (70000001642959,[(73417444922209,3176519),(75616694434669,2497897),(83923004566789,1875793)]),
  (70000002153469,[(86930132070169,1268669)]),
  (70000004195509,[]),
  (70000005787099,[(97210090258669,634441)]),
  (70000006297609,[]),
  (70000008339649,[]),
  (70000008850159,[]),
  (70000009360669,[]),
  (70000001192509,[(94085728217869,351731)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_R285 : List (ℕ × List (ℕ × ℕ)) := [
  (70000002213529,[(77303839684459,26917739),(79116391655689,157933)]),
  (70000002724039,[(70114003180609,9829639),(73404399920239,229627),(91475261879389,554089)]),
  (70000004766079,[(90307634638609,13301777)]),
  (70000005426739,[(88634758864039,3579817)]),
  (70000005937249,[(90969309862819,2012909)]),
  (70000007468779,[]),
  (70000008489799,[(79204180126459,6527551),(87961952629939,494651)]),
  (70000009000309,[(92651219772499,931169)]),
  (70000001342659,[]),
  (70000002363679,[(76171992708199,9242117),(92077282478569,157559)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_R286 : List (ℕ × List (ℕ × ℕ)) := [
  (70000002874189,[]),
  (70000004916229,[]),
  (70000005486799,[(84202757169919,284059)]),
  (70000005997309,[]),
  (70000006507819,[]),
  (70000008039349,[]),
  (70000009060369,[(73691720774059,45941347),(80530409611039,649769)]),
  (70000009570879,[(75555691312489,9659021)]),
  (70000001913229,[(70946963248549,160423)]),
  (70000002934249,[(96918747516979,298861)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_R287 : List (ℕ × List (ℕ × ℕ)) := [
  (70000003444759,[(77089565063899,5040533)]),
  (70000007048359,[(82587721547719,6356099)]),
  (70000008069379,[(73793304636439,137393)]),
  (70000008579889,[(95970365972869,7170983)]),
  (70000000922239,[]),
  (70000001432749,[(90160797398059,5640071)]),
  (70000001943259,[(78802829506789,966509)]),
  (70000003474789,[]),
  (70000004495809,[(84348300027379,17875427)]),
  (70000005006319,[])]

theorem a088647h4c_hxs : ∀ x ∈ a088647h4c_xs, 0 < x := by simp [a088647h4c_xs]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem a088647h4c_hr : a088647h4c_rs.all (a088647h4c_ruleOK (10^14) 223092870) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_c0 : a088647h4c_RowsGood (10^14) a088647h4c_P 9699690 99999999999999 a088647h4c_xs (a088647h4c_R0.map Prod.fst) :=
  a088647h4c_rows_sound (b := (10^14)) (P := a088647h4c_P) (M19 := 9699690) (M := 223092870) (hi := 99999999999999) (w := 134474) a088647h4c_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4c_hr a088647h4c_R0 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_c1 : a088647h4c_RowsGood (10^14) a088647h4c_P 9699690 99999999999999 a088647h4c_xs (a088647h4c_R1.map Prod.fst) :=
  a088647h4c_rows_sound (b := (10^14)) (P := a088647h4c_P) (M19 := 9699690) (M := 223092870) (hi := 99999999999999) (w := 134474) a088647h4c_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4c_hr a088647h4c_R1 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_c2 : a088647h4c_RowsGood (10^14) a088647h4c_P 9699690 99999999999999 a088647h4c_xs (a088647h4c_R2.map Prod.fst) :=
  a088647h4c_rows_sound (b := (10^14)) (P := a088647h4c_P) (M19 := 9699690) (M := 223092870) (hi := 99999999999999) (w := 134474) a088647h4c_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4c_hr a088647h4c_R2 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_c3 : a088647h4c_RowsGood (10^14) a088647h4c_P 9699690 99999999999999 a088647h4c_xs (a088647h4c_R3.map Prod.fst) :=
  a088647h4c_rows_sound (b := (10^14)) (P := a088647h4c_P) (M19 := 9699690) (M := 223092870) (hi := 99999999999999) (w := 134474) a088647h4c_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4c_hr a088647h4c_R3 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_c4 : a088647h4c_RowsGood (10^14) a088647h4c_P 9699690 99999999999999 a088647h4c_xs (a088647h4c_R4.map Prod.fst) :=
  a088647h4c_rows_sound (b := (10^14)) (P := a088647h4c_P) (M19 := 9699690) (M := 223092870) (hi := 99999999999999) (w := 134474) a088647h4c_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4c_hr a088647h4c_R4 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_c5 : a088647h4c_RowsGood (10^14) a088647h4c_P 9699690 99999999999999 a088647h4c_xs (a088647h4c_R5.map Prod.fst) :=
  a088647h4c_rows_sound (b := (10^14)) (P := a088647h4c_P) (M19 := 9699690) (M := 223092870) (hi := 99999999999999) (w := 134474) a088647h4c_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4c_hr a088647h4c_R5 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_c6 : a088647h4c_RowsGood (10^14) a088647h4c_P 9699690 99999999999999 a088647h4c_xs (a088647h4c_R6.map Prod.fst) :=
  a088647h4c_rows_sound (b := (10^14)) (P := a088647h4c_P) (M19 := 9699690) (M := 223092870) (hi := 99999999999999) (w := 134474) a088647h4c_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4c_hr a088647h4c_R6 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_c7 : a088647h4c_RowsGood (10^14) a088647h4c_P 9699690 99999999999999 a088647h4c_xs (a088647h4c_R7.map Prod.fst) :=
  a088647h4c_rows_sound (b := (10^14)) (P := a088647h4c_P) (M19 := 9699690) (M := 223092870) (hi := 99999999999999) (w := 134474) a088647h4c_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4c_hr a088647h4c_R7 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_c8 : a088647h4c_RowsGood (10^14) a088647h4c_P 9699690 99999999999999 a088647h4c_xs (a088647h4c_R8.map Prod.fst) :=
  a088647h4c_rows_sound (b := (10^14)) (P := a088647h4c_P) (M19 := 9699690) (M := 223092870) (hi := 99999999999999) (w := 134474) a088647h4c_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4c_hr a088647h4c_R8 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_c9 : a088647h4c_RowsGood (10^14) a088647h4c_P 9699690 99999999999999 a088647h4c_xs (a088647h4c_R9.map Prod.fst) :=
  a088647h4c_rows_sound (b := (10^14)) (P := a088647h4c_P) (M19 := 9699690) (M := 223092870) (hi := 99999999999999) (w := 134474) a088647h4c_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4c_hr a088647h4c_R9 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_c10 : a088647h4c_RowsGood (10^14) a088647h4c_P 9699690 99999999999999 a088647h4c_xs (a088647h4c_R10.map Prod.fst) :=
  a088647h4c_rows_sound (b := (10^14)) (P := a088647h4c_P) (M19 := 9699690) (M := 223092870) (hi := 99999999999999) (w := 134474) a088647h4c_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4c_hr a088647h4c_R10 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_c11 : a088647h4c_RowsGood (10^14) a088647h4c_P 9699690 99999999999999 a088647h4c_xs (a088647h4c_R11.map Prod.fst) :=
  a088647h4c_rows_sound (b := (10^14)) (P := a088647h4c_P) (M19 := 9699690) (M := 223092870) (hi := 99999999999999) (w := 134474) a088647h4c_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4c_hr a088647h4c_R11 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_c12 : a088647h4c_RowsGood (10^14) a088647h4c_P 9699690 99999999999999 a088647h4c_xs (a088647h4c_R12.map Prod.fst) :=
  a088647h4c_rows_sound (b := (10^14)) (P := a088647h4c_P) (M19 := 9699690) (M := 223092870) (hi := 99999999999999) (w := 134474) a088647h4c_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4c_hr a088647h4c_R12 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_c13 : a088647h4c_RowsGood (10^14) a088647h4c_P 9699690 99999999999999 a088647h4c_xs (a088647h4c_R13.map Prod.fst) :=
  a088647h4c_rows_sound (b := (10^14)) (P := a088647h4c_P) (M19 := 9699690) (M := 223092870) (hi := 99999999999999) (w := 134474) a088647h4c_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4c_hr a088647h4c_R13 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_c14 : a088647h4c_RowsGood (10^14) a088647h4c_P 9699690 99999999999999 a088647h4c_xs (a088647h4c_R14.map Prod.fst) :=
  a088647h4c_rows_sound (b := (10^14)) (P := a088647h4c_P) (M19 := 9699690) (M := 223092870) (hi := 99999999999999) (w := 134474) a088647h4c_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4c_hr a088647h4c_R14 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_c15 : a088647h4c_RowsGood (10^14) a088647h4c_P 9699690 99999999999999 a088647h4c_xs (a088647h4c_R15.map Prod.fst) :=
  a088647h4c_rows_sound (b := (10^14)) (P := a088647h4c_P) (M19 := 9699690) (M := 223092870) (hi := 99999999999999) (w := 134474) a088647h4c_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4c_hr a088647h4c_R15 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_c16 : a088647h4c_RowsGood (10^14) a088647h4c_P 9699690 99999999999999 a088647h4c_xs (a088647h4c_R16.map Prod.fst) :=
  a088647h4c_rows_sound (b := (10^14)) (P := a088647h4c_P) (M19 := 9699690) (M := 223092870) (hi := 99999999999999) (w := 134474) a088647h4c_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4c_hr a088647h4c_R16 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_c17 : a088647h4c_RowsGood (10^14) a088647h4c_P 9699690 99999999999999 a088647h4c_xs (a088647h4c_R17.map Prod.fst) :=
  a088647h4c_rows_sound (b := (10^14)) (P := a088647h4c_P) (M19 := 9699690) (M := 223092870) (hi := 99999999999999) (w := 134474) a088647h4c_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4c_hr a088647h4c_R17 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_c18 : a088647h4c_RowsGood (10^14) a088647h4c_P 9699690 99999999999999 a088647h4c_xs (a088647h4c_R18.map Prod.fst) :=
  a088647h4c_rows_sound (b := (10^14)) (P := a088647h4c_P) (M19 := 9699690) (M := 223092870) (hi := 99999999999999) (w := 134474) a088647h4c_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4c_hr a088647h4c_R18 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_c19 : a088647h4c_RowsGood (10^14) a088647h4c_P 9699690 99999999999999 a088647h4c_xs (a088647h4c_R19.map Prod.fst) :=
  a088647h4c_rows_sound (b := (10^14)) (P := a088647h4c_P) (M19 := 9699690) (M := 223092870) (hi := 99999999999999) (w := 134474) a088647h4c_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4c_hr a088647h4c_R19 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_c20 : a088647h4c_RowsGood (10^14) a088647h4c_P 9699690 99999999999999 a088647h4c_xs (a088647h4c_R20.map Prod.fst) :=
  a088647h4c_rows_sound (b := (10^14)) (P := a088647h4c_P) (M19 := 9699690) (M := 223092870) (hi := 99999999999999) (w := 134474) a088647h4c_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4c_hr a088647h4c_R20 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_c21 : a088647h4c_RowsGood (10^14) a088647h4c_P 9699690 99999999999999 a088647h4c_xs (a088647h4c_R21.map Prod.fst) :=
  a088647h4c_rows_sound (b := (10^14)) (P := a088647h4c_P) (M19 := 9699690) (M := 223092870) (hi := 99999999999999) (w := 134474) a088647h4c_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4c_hr a088647h4c_R21 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_c22 : a088647h4c_RowsGood (10^14) a088647h4c_P 9699690 99999999999999 a088647h4c_xs (a088647h4c_R22.map Prod.fst) :=
  a088647h4c_rows_sound (b := (10^14)) (P := a088647h4c_P) (M19 := 9699690) (M := 223092870) (hi := 99999999999999) (w := 134474) a088647h4c_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4c_hr a088647h4c_R22 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_c23 : a088647h4c_RowsGood (10^14) a088647h4c_P 9699690 99999999999999 a088647h4c_xs (a088647h4c_R23.map Prod.fst) :=
  a088647h4c_rows_sound (b := (10^14)) (P := a088647h4c_P) (M19 := 9699690) (M := 223092870) (hi := 99999999999999) (w := 134474) a088647h4c_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4c_hr a088647h4c_R23 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_c24 : a088647h4c_RowsGood (10^14) a088647h4c_P 9699690 99999999999999 a088647h4c_xs (a088647h4c_R24.map Prod.fst) :=
  a088647h4c_rows_sound (b := (10^14)) (P := a088647h4c_P) (M19 := 9699690) (M := 223092870) (hi := 99999999999999) (w := 134474) a088647h4c_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4c_hr a088647h4c_R24 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_c25 : a088647h4c_RowsGood (10^14) a088647h4c_P 9699690 99999999999999 a088647h4c_xs (a088647h4c_R25.map Prod.fst) :=
  a088647h4c_rows_sound (b := (10^14)) (P := a088647h4c_P) (M19 := 9699690) (M := 223092870) (hi := 99999999999999) (w := 134474) a088647h4c_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4c_hr a088647h4c_R25 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_c26 : a088647h4c_RowsGood (10^14) a088647h4c_P 9699690 99999999999999 a088647h4c_xs (a088647h4c_R26.map Prod.fst) :=
  a088647h4c_rows_sound (b := (10^14)) (P := a088647h4c_P) (M19 := 9699690) (M := 223092870) (hi := 99999999999999) (w := 134474) a088647h4c_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4c_hr a088647h4c_R26 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_c27 : a088647h4c_RowsGood (10^14) a088647h4c_P 9699690 99999999999999 a088647h4c_xs (a088647h4c_R27.map Prod.fst) :=
  a088647h4c_rows_sound (b := (10^14)) (P := a088647h4c_P) (M19 := 9699690) (M := 223092870) (hi := 99999999999999) (w := 134474) a088647h4c_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4c_hr a088647h4c_R27 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_c28 : a088647h4c_RowsGood (10^14) a088647h4c_P 9699690 99999999999999 a088647h4c_xs (a088647h4c_R28.map Prod.fst) :=
  a088647h4c_rows_sound (b := (10^14)) (P := a088647h4c_P) (M19 := 9699690) (M := 223092870) (hi := 99999999999999) (w := 134474) a088647h4c_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4c_hr a088647h4c_R28 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_c29 : a088647h4c_RowsGood (10^14) a088647h4c_P 9699690 99999999999999 a088647h4c_xs (a088647h4c_R29.map Prod.fst) :=
  a088647h4c_rows_sound (b := (10^14)) (P := a088647h4c_P) (M19 := 9699690) (M := 223092870) (hi := 99999999999999) (w := 134474) a088647h4c_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4c_hr a088647h4c_R29 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_c30 : a088647h4c_RowsGood (10^14) a088647h4c_P 9699690 99999999999999 a088647h4c_xs (a088647h4c_R30.map Prod.fst) :=
  a088647h4c_rows_sound (b := (10^14)) (P := a088647h4c_P) (M19 := 9699690) (M := 223092870) (hi := 99999999999999) (w := 134474) a088647h4c_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4c_hr a088647h4c_R30 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_c31 : a088647h4c_RowsGood (10^14) a088647h4c_P 9699690 99999999999999 a088647h4c_xs (a088647h4c_R31.map Prod.fst) :=
  a088647h4c_rows_sound (b := (10^14)) (P := a088647h4c_P) (M19 := 9699690) (M := 223092870) (hi := 99999999999999) (w := 134474) a088647h4c_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4c_hr a088647h4c_R31 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_c32 : a088647h4c_RowsGood (10^14) a088647h4c_P 9699690 99999999999999 a088647h4c_xs (a088647h4c_R32.map Prod.fst) :=
  a088647h4c_rows_sound (b := (10^14)) (P := a088647h4c_P) (M19 := 9699690) (M := 223092870) (hi := 99999999999999) (w := 134474) a088647h4c_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4c_hr a088647h4c_R32 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_c33 : a088647h4c_RowsGood (10^14) a088647h4c_P 9699690 99999999999999 a088647h4c_xs (a088647h4c_R33.map Prod.fst) :=
  a088647h4c_rows_sound (b := (10^14)) (P := a088647h4c_P) (M19 := 9699690) (M := 223092870) (hi := 99999999999999) (w := 134474) a088647h4c_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4c_hr a088647h4c_R33 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_c34 : a088647h4c_RowsGood (10^14) a088647h4c_P 9699690 99999999999999 a088647h4c_xs (a088647h4c_R34.map Prod.fst) :=
  a088647h4c_rows_sound (b := (10^14)) (P := a088647h4c_P) (M19 := 9699690) (M := 223092870) (hi := 99999999999999) (w := 134474) a088647h4c_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4c_hr a088647h4c_R34 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_c35 : a088647h4c_RowsGood (10^14) a088647h4c_P 9699690 99999999999999 a088647h4c_xs (a088647h4c_R35.map Prod.fst) :=
  a088647h4c_rows_sound (b := (10^14)) (P := a088647h4c_P) (M19 := 9699690) (M := 223092870) (hi := 99999999999999) (w := 134474) a088647h4c_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4c_hr a088647h4c_R35 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_c36 : a088647h4c_RowsGood (10^14) a088647h4c_P 9699690 99999999999999 a088647h4c_xs (a088647h4c_R36.map Prod.fst) :=
  a088647h4c_rows_sound (b := (10^14)) (P := a088647h4c_P) (M19 := 9699690) (M := 223092870) (hi := 99999999999999) (w := 134474) a088647h4c_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4c_hr a088647h4c_R36 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_c37 : a088647h4c_RowsGood (10^14) a088647h4c_P 9699690 99999999999999 a088647h4c_xs (a088647h4c_R37.map Prod.fst) :=
  a088647h4c_rows_sound (b := (10^14)) (P := a088647h4c_P) (M19 := 9699690) (M := 223092870) (hi := 99999999999999) (w := 134474) a088647h4c_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4c_hr a088647h4c_R37 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_c38 : a088647h4c_RowsGood (10^14) a088647h4c_P 9699690 99999999999999 a088647h4c_xs (a088647h4c_R38.map Prod.fst) :=
  a088647h4c_rows_sound (b := (10^14)) (P := a088647h4c_P) (M19 := 9699690) (M := 223092870) (hi := 99999999999999) (w := 134474) a088647h4c_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4c_hr a088647h4c_R38 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_c39 : a088647h4c_RowsGood (10^14) a088647h4c_P 9699690 99999999999999 a088647h4c_xs (a088647h4c_R39.map Prod.fst) :=
  a088647h4c_rows_sound (b := (10^14)) (P := a088647h4c_P) (M19 := 9699690) (M := 223092870) (hi := 99999999999999) (w := 134474) a088647h4c_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4c_hr a088647h4c_R39 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_c40 : a088647h4c_RowsGood (10^14) a088647h4c_P 9699690 99999999999999 a088647h4c_xs (a088647h4c_R40.map Prod.fst) :=
  a088647h4c_rows_sound (b := (10^14)) (P := a088647h4c_P) (M19 := 9699690) (M := 223092870) (hi := 99999999999999) (w := 134474) a088647h4c_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4c_hr a088647h4c_R40 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_c41 : a088647h4c_RowsGood (10^14) a088647h4c_P 9699690 99999999999999 a088647h4c_xs (a088647h4c_R41.map Prod.fst) :=
  a088647h4c_rows_sound (b := (10^14)) (P := a088647h4c_P) (M19 := 9699690) (M := 223092870) (hi := 99999999999999) (w := 134474) a088647h4c_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4c_hr a088647h4c_R41 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_c42 : a088647h4c_RowsGood (10^14) a088647h4c_P 9699690 99999999999999 a088647h4c_xs (a088647h4c_R42.map Prod.fst) :=
  a088647h4c_rows_sound (b := (10^14)) (P := a088647h4c_P) (M19 := 9699690) (M := 223092870) (hi := 99999999999999) (w := 134474) a088647h4c_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4c_hr a088647h4c_R42 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_c43 : a088647h4c_RowsGood (10^14) a088647h4c_P 9699690 99999999999999 a088647h4c_xs (a088647h4c_R43.map Prod.fst) :=
  a088647h4c_rows_sound (b := (10^14)) (P := a088647h4c_P) (M19 := 9699690) (M := 223092870) (hi := 99999999999999) (w := 134474) a088647h4c_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4c_hr a088647h4c_R43 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_c44 : a088647h4c_RowsGood (10^14) a088647h4c_P 9699690 99999999999999 a088647h4c_xs (a088647h4c_R44.map Prod.fst) :=
  a088647h4c_rows_sound (b := (10^14)) (P := a088647h4c_P) (M19 := 9699690) (M := 223092870) (hi := 99999999999999) (w := 134474) a088647h4c_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4c_hr a088647h4c_R44 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_c45 : a088647h4c_RowsGood (10^14) a088647h4c_P 9699690 99999999999999 a088647h4c_xs (a088647h4c_R45.map Prod.fst) :=
  a088647h4c_rows_sound (b := (10^14)) (P := a088647h4c_P) (M19 := 9699690) (M := 223092870) (hi := 99999999999999) (w := 134474) a088647h4c_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4c_hr a088647h4c_R45 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_c46 : a088647h4c_RowsGood (10^14) a088647h4c_P 9699690 99999999999999 a088647h4c_xs (a088647h4c_R46.map Prod.fst) :=
  a088647h4c_rows_sound (b := (10^14)) (P := a088647h4c_P) (M19 := 9699690) (M := 223092870) (hi := 99999999999999) (w := 134474) a088647h4c_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4c_hr a088647h4c_R46 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_c47 : a088647h4c_RowsGood (10^14) a088647h4c_P 9699690 99999999999999 a088647h4c_xs (a088647h4c_R47.map Prod.fst) :=
  a088647h4c_rows_sound (b := (10^14)) (P := a088647h4c_P) (M19 := 9699690) (M := 223092870) (hi := 99999999999999) (w := 134474) a088647h4c_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4c_hr a088647h4c_R47 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_c48 : a088647h4c_RowsGood (10^14) a088647h4c_P 9699690 99999999999999 a088647h4c_xs (a088647h4c_R48.map Prod.fst) :=
  a088647h4c_rows_sound (b := (10^14)) (P := a088647h4c_P) (M19 := 9699690) (M := 223092870) (hi := 99999999999999) (w := 134474) a088647h4c_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4c_hr a088647h4c_R48 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_c49 : a088647h4c_RowsGood (10^14) a088647h4c_P 9699690 99999999999999 a088647h4c_xs (a088647h4c_R49.map Prod.fst) :=
  a088647h4c_rows_sound (b := (10^14)) (P := a088647h4c_P) (M19 := 9699690) (M := 223092870) (hi := 99999999999999) (w := 134474) a088647h4c_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4c_hr a088647h4c_R49 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_c50 : a088647h4c_RowsGood (10^14) a088647h4c_P 9699690 99999999999999 a088647h4c_xs (a088647h4c_R50.map Prod.fst) :=
  a088647h4c_rows_sound (b := (10^14)) (P := a088647h4c_P) (M19 := 9699690) (M := 223092870) (hi := 99999999999999) (w := 134474) a088647h4c_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4c_hr a088647h4c_R50 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_c51 : a088647h4c_RowsGood (10^14) a088647h4c_P 9699690 99999999999999 a088647h4c_xs (a088647h4c_R51.map Prod.fst) :=
  a088647h4c_rows_sound (b := (10^14)) (P := a088647h4c_P) (M19 := 9699690) (M := 223092870) (hi := 99999999999999) (w := 134474) a088647h4c_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4c_hr a088647h4c_R51 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_c52 : a088647h4c_RowsGood (10^14) a088647h4c_P 9699690 99999999999999 a088647h4c_xs (a088647h4c_R52.map Prod.fst) :=
  a088647h4c_rows_sound (b := (10^14)) (P := a088647h4c_P) (M19 := 9699690) (M := 223092870) (hi := 99999999999999) (w := 134474) a088647h4c_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4c_hr a088647h4c_R52 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_c53 : a088647h4c_RowsGood (10^14) a088647h4c_P 9699690 99999999999999 a088647h4c_xs (a088647h4c_R53.map Prod.fst) :=
  a088647h4c_rows_sound (b := (10^14)) (P := a088647h4c_P) (M19 := 9699690) (M := 223092870) (hi := 99999999999999) (w := 134474) a088647h4c_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4c_hr a088647h4c_R53 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_c54 : a088647h4c_RowsGood (10^14) a088647h4c_P 9699690 99999999999999 a088647h4c_xs (a088647h4c_R54.map Prod.fst) :=
  a088647h4c_rows_sound (b := (10^14)) (P := a088647h4c_P) (M19 := 9699690) (M := 223092870) (hi := 99999999999999) (w := 134474) a088647h4c_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4c_hr a088647h4c_R54 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_c55 : a088647h4c_RowsGood (10^14) a088647h4c_P 9699690 99999999999999 a088647h4c_xs (a088647h4c_R55.map Prod.fst) :=
  a088647h4c_rows_sound (b := (10^14)) (P := a088647h4c_P) (M19 := 9699690) (M := 223092870) (hi := 99999999999999) (w := 134474) a088647h4c_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4c_hr a088647h4c_R55 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_c56 : a088647h4c_RowsGood (10^14) a088647h4c_P 9699690 99999999999999 a088647h4c_xs (a088647h4c_R56.map Prod.fst) :=
  a088647h4c_rows_sound (b := (10^14)) (P := a088647h4c_P) (M19 := 9699690) (M := 223092870) (hi := 99999999999999) (w := 134474) a088647h4c_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4c_hr a088647h4c_R56 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_c57 : a088647h4c_RowsGood (10^14) a088647h4c_P 9699690 99999999999999 a088647h4c_xs (a088647h4c_R57.map Prod.fst) :=
  a088647h4c_rows_sound (b := (10^14)) (P := a088647h4c_P) (M19 := 9699690) (M := 223092870) (hi := 99999999999999) (w := 134474) a088647h4c_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4c_hr a088647h4c_R57 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_c58 : a088647h4c_RowsGood (10^14) a088647h4c_P 9699690 99999999999999 a088647h4c_xs (a088647h4c_R58.map Prod.fst) :=
  a088647h4c_rows_sound (b := (10^14)) (P := a088647h4c_P) (M19 := 9699690) (M := 223092870) (hi := 99999999999999) (w := 134474) a088647h4c_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4c_hr a088647h4c_R58 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_c59 : a088647h4c_RowsGood (10^14) a088647h4c_P 9699690 99999999999999 a088647h4c_xs (a088647h4c_R59.map Prod.fst) :=
  a088647h4c_rows_sound (b := (10^14)) (P := a088647h4c_P) (M19 := 9699690) (M := 223092870) (hi := 99999999999999) (w := 134474) a088647h4c_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4c_hr a088647h4c_R59 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_c60 : a088647h4c_RowsGood (10^14) a088647h4c_P 9699690 99999999999999 a088647h4c_xs (a088647h4c_R60.map Prod.fst) :=
  a088647h4c_rows_sound (b := (10^14)) (P := a088647h4c_P) (M19 := 9699690) (M := 223092870) (hi := 99999999999999) (w := 134474) a088647h4c_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4c_hr a088647h4c_R60 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_c61 : a088647h4c_RowsGood (10^14) a088647h4c_P 9699690 99999999999999 a088647h4c_xs (a088647h4c_R61.map Prod.fst) :=
  a088647h4c_rows_sound (b := (10^14)) (P := a088647h4c_P) (M19 := 9699690) (M := 223092870) (hi := 99999999999999) (w := 134474) a088647h4c_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4c_hr a088647h4c_R61 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_c62 : a088647h4c_RowsGood (10^14) a088647h4c_P 9699690 99999999999999 a088647h4c_xs (a088647h4c_R62.map Prod.fst) :=
  a088647h4c_rows_sound (b := (10^14)) (P := a088647h4c_P) (M19 := 9699690) (M := 223092870) (hi := 99999999999999) (w := 134474) a088647h4c_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4c_hr a088647h4c_R62 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_c63 : a088647h4c_RowsGood (10^14) a088647h4c_P 9699690 99999999999999 a088647h4c_xs (a088647h4c_R63.map Prod.fst) :=
  a088647h4c_rows_sound (b := (10^14)) (P := a088647h4c_P) (M19 := 9699690) (M := 223092870) (hi := 99999999999999) (w := 134474) a088647h4c_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4c_hr a088647h4c_R63 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_c64 : a088647h4c_RowsGood (10^14) a088647h4c_P 9699690 99999999999999 a088647h4c_xs (a088647h4c_R64.map Prod.fst) :=
  a088647h4c_rows_sound (b := (10^14)) (P := a088647h4c_P) (M19 := 9699690) (M := 223092870) (hi := 99999999999999) (w := 134474) a088647h4c_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4c_hr a088647h4c_R64 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_c65 : a088647h4c_RowsGood (10^14) a088647h4c_P 9699690 99999999999999 a088647h4c_xs (a088647h4c_R65.map Prod.fst) :=
  a088647h4c_rows_sound (b := (10^14)) (P := a088647h4c_P) (M19 := 9699690) (M := 223092870) (hi := 99999999999999) (w := 134474) a088647h4c_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4c_hr a088647h4c_R65 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_c66 : a088647h4c_RowsGood (10^14) a088647h4c_P 9699690 99999999999999 a088647h4c_xs (a088647h4c_R66.map Prod.fst) :=
  a088647h4c_rows_sound (b := (10^14)) (P := a088647h4c_P) (M19 := 9699690) (M := 223092870) (hi := 99999999999999) (w := 134474) a088647h4c_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4c_hr a088647h4c_R66 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_c67 : a088647h4c_RowsGood (10^14) a088647h4c_P 9699690 99999999999999 a088647h4c_xs (a088647h4c_R67.map Prod.fst) :=
  a088647h4c_rows_sound (b := (10^14)) (P := a088647h4c_P) (M19 := 9699690) (M := 223092870) (hi := 99999999999999) (w := 134474) a088647h4c_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4c_hr a088647h4c_R67 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_c68 : a088647h4c_RowsGood (10^14) a088647h4c_P 9699690 99999999999999 a088647h4c_xs (a088647h4c_R68.map Prod.fst) :=
  a088647h4c_rows_sound (b := (10^14)) (P := a088647h4c_P) (M19 := 9699690) (M := 223092870) (hi := 99999999999999) (w := 134474) a088647h4c_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4c_hr a088647h4c_R68 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_c69 : a088647h4c_RowsGood (10^14) a088647h4c_P 9699690 99999999999999 a088647h4c_xs (a088647h4c_R69.map Prod.fst) :=
  a088647h4c_rows_sound (b := (10^14)) (P := a088647h4c_P) (M19 := 9699690) (M := 223092870) (hi := 99999999999999) (w := 134474) a088647h4c_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4c_hr a088647h4c_R69 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_c70 : a088647h4c_RowsGood (10^14) a088647h4c_P 9699690 99999999999999 a088647h4c_xs (a088647h4c_R70.map Prod.fst) :=
  a088647h4c_rows_sound (b := (10^14)) (P := a088647h4c_P) (M19 := 9699690) (M := 223092870) (hi := 99999999999999) (w := 134474) a088647h4c_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4c_hr a088647h4c_R70 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_c71 : a088647h4c_RowsGood (10^14) a088647h4c_P 9699690 99999999999999 a088647h4c_xs (a088647h4c_R71.map Prod.fst) :=
  a088647h4c_rows_sound (b := (10^14)) (P := a088647h4c_P) (M19 := 9699690) (M := 223092870) (hi := 99999999999999) (w := 134474) a088647h4c_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4c_hr a088647h4c_R71 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_c72 : a088647h4c_RowsGood (10^14) a088647h4c_P 9699690 99999999999999 a088647h4c_xs (a088647h4c_R72.map Prod.fst) :=
  a088647h4c_rows_sound (b := (10^14)) (P := a088647h4c_P) (M19 := 9699690) (M := 223092870) (hi := 99999999999999) (w := 134474) a088647h4c_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4c_hr a088647h4c_R72 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_c73 : a088647h4c_RowsGood (10^14) a088647h4c_P 9699690 99999999999999 a088647h4c_xs (a088647h4c_R73.map Prod.fst) :=
  a088647h4c_rows_sound (b := (10^14)) (P := a088647h4c_P) (M19 := 9699690) (M := 223092870) (hi := 99999999999999) (w := 134474) a088647h4c_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4c_hr a088647h4c_R73 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_c74 : a088647h4c_RowsGood (10^14) a088647h4c_P 9699690 99999999999999 a088647h4c_xs (a088647h4c_R74.map Prod.fst) :=
  a088647h4c_rows_sound (b := (10^14)) (P := a088647h4c_P) (M19 := 9699690) (M := 223092870) (hi := 99999999999999) (w := 134474) a088647h4c_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4c_hr a088647h4c_R74 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_c75 : a088647h4c_RowsGood (10^14) a088647h4c_P 9699690 99999999999999 a088647h4c_xs (a088647h4c_R75.map Prod.fst) :=
  a088647h4c_rows_sound (b := (10^14)) (P := a088647h4c_P) (M19 := 9699690) (M := 223092870) (hi := 99999999999999) (w := 134474) a088647h4c_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4c_hr a088647h4c_R75 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_c76 : a088647h4c_RowsGood (10^14) a088647h4c_P 9699690 99999999999999 a088647h4c_xs (a088647h4c_R76.map Prod.fst) :=
  a088647h4c_rows_sound (b := (10^14)) (P := a088647h4c_P) (M19 := 9699690) (M := 223092870) (hi := 99999999999999) (w := 134474) a088647h4c_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4c_hr a088647h4c_R76 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_c77 : a088647h4c_RowsGood (10^14) a088647h4c_P 9699690 99999999999999 a088647h4c_xs (a088647h4c_R77.map Prod.fst) :=
  a088647h4c_rows_sound (b := (10^14)) (P := a088647h4c_P) (M19 := 9699690) (M := 223092870) (hi := 99999999999999) (w := 134474) a088647h4c_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4c_hr a088647h4c_R77 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_c78 : a088647h4c_RowsGood (10^14) a088647h4c_P 9699690 99999999999999 a088647h4c_xs (a088647h4c_R78.map Prod.fst) :=
  a088647h4c_rows_sound (b := (10^14)) (P := a088647h4c_P) (M19 := 9699690) (M := 223092870) (hi := 99999999999999) (w := 134474) a088647h4c_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4c_hr a088647h4c_R78 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_c79 : a088647h4c_RowsGood (10^14) a088647h4c_P 9699690 99999999999999 a088647h4c_xs (a088647h4c_R79.map Prod.fst) :=
  a088647h4c_rows_sound (b := (10^14)) (P := a088647h4c_P) (M19 := 9699690) (M := 223092870) (hi := 99999999999999) (w := 134474) a088647h4c_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4c_hr a088647h4c_R79 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_c80 : a088647h4c_RowsGood (10^14) a088647h4c_P 9699690 99999999999999 a088647h4c_xs (a088647h4c_R80.map Prod.fst) :=
  a088647h4c_rows_sound (b := (10^14)) (P := a088647h4c_P) (M19 := 9699690) (M := 223092870) (hi := 99999999999999) (w := 134474) a088647h4c_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4c_hr a088647h4c_R80 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_c81 : a088647h4c_RowsGood (10^14) a088647h4c_P 9699690 99999999999999 a088647h4c_xs (a088647h4c_R81.map Prod.fst) :=
  a088647h4c_rows_sound (b := (10^14)) (P := a088647h4c_P) (M19 := 9699690) (M := 223092870) (hi := 99999999999999) (w := 134474) a088647h4c_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4c_hr a088647h4c_R81 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_c82 : a088647h4c_RowsGood (10^14) a088647h4c_P 9699690 99999999999999 a088647h4c_xs (a088647h4c_R82.map Prod.fst) :=
  a088647h4c_rows_sound (b := (10^14)) (P := a088647h4c_P) (M19 := 9699690) (M := 223092870) (hi := 99999999999999) (w := 134474) a088647h4c_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4c_hr a088647h4c_R82 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_c83 : a088647h4c_RowsGood (10^14) a088647h4c_P 9699690 99999999999999 a088647h4c_xs (a088647h4c_R83.map Prod.fst) :=
  a088647h4c_rows_sound (b := (10^14)) (P := a088647h4c_P) (M19 := 9699690) (M := 223092870) (hi := 99999999999999) (w := 134474) a088647h4c_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4c_hr a088647h4c_R83 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_c84 : a088647h4c_RowsGood (10^14) a088647h4c_P 9699690 99999999999999 a088647h4c_xs (a088647h4c_R84.map Prod.fst) :=
  a088647h4c_rows_sound (b := (10^14)) (P := a088647h4c_P) (M19 := 9699690) (M := 223092870) (hi := 99999999999999) (w := 134474) a088647h4c_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4c_hr a088647h4c_R84 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_c85 : a088647h4c_RowsGood (10^14) a088647h4c_P 9699690 99999999999999 a088647h4c_xs (a088647h4c_R85.map Prod.fst) :=
  a088647h4c_rows_sound (b := (10^14)) (P := a088647h4c_P) (M19 := 9699690) (M := 223092870) (hi := 99999999999999) (w := 134474) a088647h4c_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4c_hr a088647h4c_R85 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_c86 : a088647h4c_RowsGood (10^14) a088647h4c_P 9699690 99999999999999 a088647h4c_xs (a088647h4c_R86.map Prod.fst) :=
  a088647h4c_rows_sound (b := (10^14)) (P := a088647h4c_P) (M19 := 9699690) (M := 223092870) (hi := 99999999999999) (w := 134474) a088647h4c_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4c_hr a088647h4c_R86 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_c87 : a088647h4c_RowsGood (10^14) a088647h4c_P 9699690 99999999999999 a088647h4c_xs (a088647h4c_R87.map Prod.fst) :=
  a088647h4c_rows_sound (b := (10^14)) (P := a088647h4c_P) (M19 := 9699690) (M := 223092870) (hi := 99999999999999) (w := 134474) a088647h4c_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4c_hr a088647h4c_R87 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_c88 : a088647h4c_RowsGood (10^14) a088647h4c_P 9699690 99999999999999 a088647h4c_xs (a088647h4c_R88.map Prod.fst) :=
  a088647h4c_rows_sound (b := (10^14)) (P := a088647h4c_P) (M19 := 9699690) (M := 223092870) (hi := 99999999999999) (w := 134474) a088647h4c_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4c_hr a088647h4c_R88 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_c89 : a088647h4c_RowsGood (10^14) a088647h4c_P 9699690 99999999999999 a088647h4c_xs (a088647h4c_R89.map Prod.fst) :=
  a088647h4c_rows_sound (b := (10^14)) (P := a088647h4c_P) (M19 := 9699690) (M := 223092870) (hi := 99999999999999) (w := 134474) a088647h4c_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4c_hr a088647h4c_R89 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_c90 : a088647h4c_RowsGood (10^14) a088647h4c_P 9699690 99999999999999 a088647h4c_xs (a088647h4c_R90.map Prod.fst) :=
  a088647h4c_rows_sound (b := (10^14)) (P := a088647h4c_P) (M19 := 9699690) (M := 223092870) (hi := 99999999999999) (w := 134474) a088647h4c_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4c_hr a088647h4c_R90 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_c91 : a088647h4c_RowsGood (10^14) a088647h4c_P 9699690 99999999999999 a088647h4c_xs (a088647h4c_R91.map Prod.fst) :=
  a088647h4c_rows_sound (b := (10^14)) (P := a088647h4c_P) (M19 := 9699690) (M := 223092870) (hi := 99999999999999) (w := 134474) a088647h4c_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4c_hr a088647h4c_R91 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_c92 : a088647h4c_RowsGood (10^14) a088647h4c_P 9699690 99999999999999 a088647h4c_xs (a088647h4c_R92.map Prod.fst) :=
  a088647h4c_rows_sound (b := (10^14)) (P := a088647h4c_P) (M19 := 9699690) (M := 223092870) (hi := 99999999999999) (w := 134474) a088647h4c_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4c_hr a088647h4c_R92 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_c93 : a088647h4c_RowsGood (10^14) a088647h4c_P 9699690 99999999999999 a088647h4c_xs (a088647h4c_R93.map Prod.fst) :=
  a088647h4c_rows_sound (b := (10^14)) (P := a088647h4c_P) (M19 := 9699690) (M := 223092870) (hi := 99999999999999) (w := 134474) a088647h4c_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4c_hr a088647h4c_R93 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_c94 : a088647h4c_RowsGood (10^14) a088647h4c_P 9699690 99999999999999 a088647h4c_xs (a088647h4c_R94.map Prod.fst) :=
  a088647h4c_rows_sound (b := (10^14)) (P := a088647h4c_P) (M19 := 9699690) (M := 223092870) (hi := 99999999999999) (w := 134474) a088647h4c_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4c_hr a088647h4c_R94 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_c95 : a088647h4c_RowsGood (10^14) a088647h4c_P 9699690 99999999999999 a088647h4c_xs (a088647h4c_R95.map Prod.fst) :=
  a088647h4c_rows_sound (b := (10^14)) (P := a088647h4c_P) (M19 := 9699690) (M := 223092870) (hi := 99999999999999) (w := 134474) a088647h4c_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4c_hr a088647h4c_R95 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_c96 : a088647h4c_RowsGood (10^14) a088647h4c_P 9699690 99999999999999 a088647h4c_xs (a088647h4c_R96.map Prod.fst) :=
  a088647h4c_rows_sound (b := (10^14)) (P := a088647h4c_P) (M19 := 9699690) (M := 223092870) (hi := 99999999999999) (w := 134474) a088647h4c_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4c_hr a088647h4c_R96 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_c97 : a088647h4c_RowsGood (10^14) a088647h4c_P 9699690 99999999999999 a088647h4c_xs (a088647h4c_R97.map Prod.fst) :=
  a088647h4c_rows_sound (b := (10^14)) (P := a088647h4c_P) (M19 := 9699690) (M := 223092870) (hi := 99999999999999) (w := 134474) a088647h4c_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4c_hr a088647h4c_R97 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_c98 : a088647h4c_RowsGood (10^14) a088647h4c_P 9699690 99999999999999 a088647h4c_xs (a088647h4c_R98.map Prod.fst) :=
  a088647h4c_rows_sound (b := (10^14)) (P := a088647h4c_P) (M19 := 9699690) (M := 223092870) (hi := 99999999999999) (w := 134474) a088647h4c_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4c_hr a088647h4c_R98 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_c99 : a088647h4c_RowsGood (10^14) a088647h4c_P 9699690 99999999999999 a088647h4c_xs (a088647h4c_R99.map Prod.fst) :=
  a088647h4c_rows_sound (b := (10^14)) (P := a088647h4c_P) (M19 := 9699690) (M := 223092870) (hi := 99999999999999) (w := 134474) a088647h4c_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4c_hr a088647h4c_R99 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_c100 : a088647h4c_RowsGood (10^14) a088647h4c_P 9699690 99999999999999 a088647h4c_xs (a088647h4c_R100.map Prod.fst) :=
  a088647h4c_rows_sound (b := (10^14)) (P := a088647h4c_P) (M19 := 9699690) (M := 223092870) (hi := 99999999999999) (w := 134474) a088647h4c_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4c_hr a088647h4c_R100 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_c101 : a088647h4c_RowsGood (10^14) a088647h4c_P 9699690 99999999999999 a088647h4c_xs (a088647h4c_R101.map Prod.fst) :=
  a088647h4c_rows_sound (b := (10^14)) (P := a088647h4c_P) (M19 := 9699690) (M := 223092870) (hi := 99999999999999) (w := 134474) a088647h4c_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4c_hr a088647h4c_R101 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_c102 : a088647h4c_RowsGood (10^14) a088647h4c_P 9699690 99999999999999 a088647h4c_xs (a088647h4c_R102.map Prod.fst) :=
  a088647h4c_rows_sound (b := (10^14)) (P := a088647h4c_P) (M19 := 9699690) (M := 223092870) (hi := 99999999999999) (w := 134474) a088647h4c_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4c_hr a088647h4c_R102 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_c103 : a088647h4c_RowsGood (10^14) a088647h4c_P 9699690 99999999999999 a088647h4c_xs (a088647h4c_R103.map Prod.fst) :=
  a088647h4c_rows_sound (b := (10^14)) (P := a088647h4c_P) (M19 := 9699690) (M := 223092870) (hi := 99999999999999) (w := 134474) a088647h4c_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4c_hr a088647h4c_R103 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_c104 : a088647h4c_RowsGood (10^14) a088647h4c_P 9699690 99999999999999 a088647h4c_xs (a088647h4c_R104.map Prod.fst) :=
  a088647h4c_rows_sound (b := (10^14)) (P := a088647h4c_P) (M19 := 9699690) (M := 223092870) (hi := 99999999999999) (w := 134474) a088647h4c_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4c_hr a088647h4c_R104 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_c105 : a088647h4c_RowsGood (10^14) a088647h4c_P 9699690 99999999999999 a088647h4c_xs (a088647h4c_R105.map Prod.fst) :=
  a088647h4c_rows_sound (b := (10^14)) (P := a088647h4c_P) (M19 := 9699690) (M := 223092870) (hi := 99999999999999) (w := 134474) a088647h4c_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4c_hr a088647h4c_R105 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_c106 : a088647h4c_RowsGood (10^14) a088647h4c_P 9699690 99999999999999 a088647h4c_xs (a088647h4c_R106.map Prod.fst) :=
  a088647h4c_rows_sound (b := (10^14)) (P := a088647h4c_P) (M19 := 9699690) (M := 223092870) (hi := 99999999999999) (w := 134474) a088647h4c_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4c_hr a088647h4c_R106 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_c107 : a088647h4c_RowsGood (10^14) a088647h4c_P 9699690 99999999999999 a088647h4c_xs (a088647h4c_R107.map Prod.fst) :=
  a088647h4c_rows_sound (b := (10^14)) (P := a088647h4c_P) (M19 := 9699690) (M := 223092870) (hi := 99999999999999) (w := 134474) a088647h4c_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4c_hr a088647h4c_R107 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_c108 : a088647h4c_RowsGood (10^14) a088647h4c_P 9699690 99999999999999 a088647h4c_xs (a088647h4c_R108.map Prod.fst) :=
  a088647h4c_rows_sound (b := (10^14)) (P := a088647h4c_P) (M19 := 9699690) (M := 223092870) (hi := 99999999999999) (w := 134474) a088647h4c_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4c_hr a088647h4c_R108 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_c109 : a088647h4c_RowsGood (10^14) a088647h4c_P 9699690 99999999999999 a088647h4c_xs (a088647h4c_R109.map Prod.fst) :=
  a088647h4c_rows_sound (b := (10^14)) (P := a088647h4c_P) (M19 := 9699690) (M := 223092870) (hi := 99999999999999) (w := 134474) a088647h4c_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4c_hr a088647h4c_R109 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_c110 : a088647h4c_RowsGood (10^14) a088647h4c_P 9699690 99999999999999 a088647h4c_xs (a088647h4c_R110.map Prod.fst) :=
  a088647h4c_rows_sound (b := (10^14)) (P := a088647h4c_P) (M19 := 9699690) (M := 223092870) (hi := 99999999999999) (w := 134474) a088647h4c_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4c_hr a088647h4c_R110 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_c111 : a088647h4c_RowsGood (10^14) a088647h4c_P 9699690 99999999999999 a088647h4c_xs (a088647h4c_R111.map Prod.fst) :=
  a088647h4c_rows_sound (b := (10^14)) (P := a088647h4c_P) (M19 := 9699690) (M := 223092870) (hi := 99999999999999) (w := 134474) a088647h4c_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4c_hr a088647h4c_R111 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_c112 : a088647h4c_RowsGood (10^14) a088647h4c_P 9699690 99999999999999 a088647h4c_xs (a088647h4c_R112.map Prod.fst) :=
  a088647h4c_rows_sound (b := (10^14)) (P := a088647h4c_P) (M19 := 9699690) (M := 223092870) (hi := 99999999999999) (w := 134474) a088647h4c_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4c_hr a088647h4c_R112 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_c113 : a088647h4c_RowsGood (10^14) a088647h4c_P 9699690 99999999999999 a088647h4c_xs (a088647h4c_R113.map Prod.fst) :=
  a088647h4c_rows_sound (b := (10^14)) (P := a088647h4c_P) (M19 := 9699690) (M := 223092870) (hi := 99999999999999) (w := 134474) a088647h4c_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4c_hr a088647h4c_R113 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_c114 : a088647h4c_RowsGood (10^14) a088647h4c_P 9699690 99999999999999 a088647h4c_xs (a088647h4c_R114.map Prod.fst) :=
  a088647h4c_rows_sound (b := (10^14)) (P := a088647h4c_P) (M19 := 9699690) (M := 223092870) (hi := 99999999999999) (w := 134474) a088647h4c_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4c_hr a088647h4c_R114 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_c115 : a088647h4c_RowsGood (10^14) a088647h4c_P 9699690 99999999999999 a088647h4c_xs (a088647h4c_R115.map Prod.fst) :=
  a088647h4c_rows_sound (b := (10^14)) (P := a088647h4c_P) (M19 := 9699690) (M := 223092870) (hi := 99999999999999) (w := 134474) a088647h4c_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4c_hr a088647h4c_R115 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_c116 : a088647h4c_RowsGood (10^14) a088647h4c_P 9699690 99999999999999 a088647h4c_xs (a088647h4c_R116.map Prod.fst) :=
  a088647h4c_rows_sound (b := (10^14)) (P := a088647h4c_P) (M19 := 9699690) (M := 223092870) (hi := 99999999999999) (w := 134474) a088647h4c_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4c_hr a088647h4c_R116 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_c117 : a088647h4c_RowsGood (10^14) a088647h4c_P 9699690 99999999999999 a088647h4c_xs (a088647h4c_R117.map Prod.fst) :=
  a088647h4c_rows_sound (b := (10^14)) (P := a088647h4c_P) (M19 := 9699690) (M := 223092870) (hi := 99999999999999) (w := 134474) a088647h4c_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4c_hr a088647h4c_R117 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_c118 : a088647h4c_RowsGood (10^14) a088647h4c_P 9699690 99999999999999 a088647h4c_xs (a088647h4c_R118.map Prod.fst) :=
  a088647h4c_rows_sound (b := (10^14)) (P := a088647h4c_P) (M19 := 9699690) (M := 223092870) (hi := 99999999999999) (w := 134474) a088647h4c_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4c_hr a088647h4c_R118 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_c119 : a088647h4c_RowsGood (10^14) a088647h4c_P 9699690 99999999999999 a088647h4c_xs (a088647h4c_R119.map Prod.fst) :=
  a088647h4c_rows_sound (b := (10^14)) (P := a088647h4c_P) (M19 := 9699690) (M := 223092870) (hi := 99999999999999) (w := 134474) a088647h4c_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4c_hr a088647h4c_R119 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_c120 : a088647h4c_RowsGood (10^14) a088647h4c_P 9699690 99999999999999 a088647h4c_xs (a088647h4c_R120.map Prod.fst) :=
  a088647h4c_rows_sound (b := (10^14)) (P := a088647h4c_P) (M19 := 9699690) (M := 223092870) (hi := 99999999999999) (w := 134474) a088647h4c_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4c_hr a088647h4c_R120 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_c121 : a088647h4c_RowsGood (10^14) a088647h4c_P 9699690 99999999999999 a088647h4c_xs (a088647h4c_R121.map Prod.fst) :=
  a088647h4c_rows_sound (b := (10^14)) (P := a088647h4c_P) (M19 := 9699690) (M := 223092870) (hi := 99999999999999) (w := 134474) a088647h4c_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4c_hr a088647h4c_R121 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_c122 : a088647h4c_RowsGood (10^14) a088647h4c_P 9699690 99999999999999 a088647h4c_xs (a088647h4c_R122.map Prod.fst) :=
  a088647h4c_rows_sound (b := (10^14)) (P := a088647h4c_P) (M19 := 9699690) (M := 223092870) (hi := 99999999999999) (w := 134474) a088647h4c_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4c_hr a088647h4c_R122 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_c123 : a088647h4c_RowsGood (10^14) a088647h4c_P 9699690 99999999999999 a088647h4c_xs (a088647h4c_R123.map Prod.fst) :=
  a088647h4c_rows_sound (b := (10^14)) (P := a088647h4c_P) (M19 := 9699690) (M := 223092870) (hi := 99999999999999) (w := 134474) a088647h4c_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4c_hr a088647h4c_R123 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_c124 : a088647h4c_RowsGood (10^14) a088647h4c_P 9699690 99999999999999 a088647h4c_xs (a088647h4c_R124.map Prod.fst) :=
  a088647h4c_rows_sound (b := (10^14)) (P := a088647h4c_P) (M19 := 9699690) (M := 223092870) (hi := 99999999999999) (w := 134474) a088647h4c_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4c_hr a088647h4c_R124 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_c125 : a088647h4c_RowsGood (10^14) a088647h4c_P 9699690 99999999999999 a088647h4c_xs (a088647h4c_R125.map Prod.fst) :=
  a088647h4c_rows_sound (b := (10^14)) (P := a088647h4c_P) (M19 := 9699690) (M := 223092870) (hi := 99999999999999) (w := 134474) a088647h4c_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4c_hr a088647h4c_R125 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_c126 : a088647h4c_RowsGood (10^14) a088647h4c_P 9699690 99999999999999 a088647h4c_xs (a088647h4c_R126.map Prod.fst) :=
  a088647h4c_rows_sound (b := (10^14)) (P := a088647h4c_P) (M19 := 9699690) (M := 223092870) (hi := 99999999999999) (w := 134474) a088647h4c_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4c_hr a088647h4c_R126 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_c127 : a088647h4c_RowsGood (10^14) a088647h4c_P 9699690 99999999999999 a088647h4c_xs (a088647h4c_R127.map Prod.fst) :=
  a088647h4c_rows_sound (b := (10^14)) (P := a088647h4c_P) (M19 := 9699690) (M := 223092870) (hi := 99999999999999) (w := 134474) a088647h4c_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4c_hr a088647h4c_R127 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_c128 : a088647h4c_RowsGood (10^14) a088647h4c_P 9699690 99999999999999 a088647h4c_xs (a088647h4c_R128.map Prod.fst) :=
  a088647h4c_rows_sound (b := (10^14)) (P := a088647h4c_P) (M19 := 9699690) (M := 223092870) (hi := 99999999999999) (w := 134474) a088647h4c_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4c_hr a088647h4c_R128 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_c129 : a088647h4c_RowsGood (10^14) a088647h4c_P 9699690 99999999999999 a088647h4c_xs (a088647h4c_R129.map Prod.fst) :=
  a088647h4c_rows_sound (b := (10^14)) (P := a088647h4c_P) (M19 := 9699690) (M := 223092870) (hi := 99999999999999) (w := 134474) a088647h4c_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4c_hr a088647h4c_R129 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_c130 : a088647h4c_RowsGood (10^14) a088647h4c_P 9699690 99999999999999 a088647h4c_xs (a088647h4c_R130.map Prod.fst) :=
  a088647h4c_rows_sound (b := (10^14)) (P := a088647h4c_P) (M19 := 9699690) (M := 223092870) (hi := 99999999999999) (w := 134474) a088647h4c_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4c_hr a088647h4c_R130 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_c131 : a088647h4c_RowsGood (10^14) a088647h4c_P 9699690 99999999999999 a088647h4c_xs (a088647h4c_R131.map Prod.fst) :=
  a088647h4c_rows_sound (b := (10^14)) (P := a088647h4c_P) (M19 := 9699690) (M := 223092870) (hi := 99999999999999) (w := 134474) a088647h4c_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4c_hr a088647h4c_R131 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_c132 : a088647h4c_RowsGood (10^14) a088647h4c_P 9699690 99999999999999 a088647h4c_xs (a088647h4c_R132.map Prod.fst) :=
  a088647h4c_rows_sound (b := (10^14)) (P := a088647h4c_P) (M19 := 9699690) (M := 223092870) (hi := 99999999999999) (w := 134474) a088647h4c_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4c_hr a088647h4c_R132 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_c133 : a088647h4c_RowsGood (10^14) a088647h4c_P 9699690 99999999999999 a088647h4c_xs (a088647h4c_R133.map Prod.fst) :=
  a088647h4c_rows_sound (b := (10^14)) (P := a088647h4c_P) (M19 := 9699690) (M := 223092870) (hi := 99999999999999) (w := 134474) a088647h4c_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4c_hr a088647h4c_R133 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_c134 : a088647h4c_RowsGood (10^14) a088647h4c_P 9699690 99999999999999 a088647h4c_xs (a088647h4c_R134.map Prod.fst) :=
  a088647h4c_rows_sound (b := (10^14)) (P := a088647h4c_P) (M19 := 9699690) (M := 223092870) (hi := 99999999999999) (w := 134474) a088647h4c_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4c_hr a088647h4c_R134 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_c135 : a088647h4c_RowsGood (10^14) a088647h4c_P 9699690 99999999999999 a088647h4c_xs (a088647h4c_R135.map Prod.fst) :=
  a088647h4c_rows_sound (b := (10^14)) (P := a088647h4c_P) (M19 := 9699690) (M := 223092870) (hi := 99999999999999) (w := 134474) a088647h4c_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4c_hr a088647h4c_R135 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_c136 : a088647h4c_RowsGood (10^14) a088647h4c_P 9699690 99999999999999 a088647h4c_xs (a088647h4c_R136.map Prod.fst) :=
  a088647h4c_rows_sound (b := (10^14)) (P := a088647h4c_P) (M19 := 9699690) (M := 223092870) (hi := 99999999999999) (w := 134474) a088647h4c_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4c_hr a088647h4c_R136 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_c137 : a088647h4c_RowsGood (10^14) a088647h4c_P 9699690 99999999999999 a088647h4c_xs (a088647h4c_R137.map Prod.fst) :=
  a088647h4c_rows_sound (b := (10^14)) (P := a088647h4c_P) (M19 := 9699690) (M := 223092870) (hi := 99999999999999) (w := 134474) a088647h4c_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4c_hr a088647h4c_R137 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_c138 : a088647h4c_RowsGood (10^14) a088647h4c_P 9699690 99999999999999 a088647h4c_xs (a088647h4c_R138.map Prod.fst) :=
  a088647h4c_rows_sound (b := (10^14)) (P := a088647h4c_P) (M19 := 9699690) (M := 223092870) (hi := 99999999999999) (w := 134474) a088647h4c_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4c_hr a088647h4c_R138 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_c139 : a088647h4c_RowsGood (10^14) a088647h4c_P 9699690 99999999999999 a088647h4c_xs (a088647h4c_R139.map Prod.fst) :=
  a088647h4c_rows_sound (b := (10^14)) (P := a088647h4c_P) (M19 := 9699690) (M := 223092870) (hi := 99999999999999) (w := 134474) a088647h4c_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4c_hr a088647h4c_R139 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_c140 : a088647h4c_RowsGood (10^14) a088647h4c_P 9699690 99999999999999 a088647h4c_xs (a088647h4c_R140.map Prod.fst) :=
  a088647h4c_rows_sound (b := (10^14)) (P := a088647h4c_P) (M19 := 9699690) (M := 223092870) (hi := 99999999999999) (w := 134474) a088647h4c_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4c_hr a088647h4c_R140 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_c141 : a088647h4c_RowsGood (10^14) a088647h4c_P 9699690 99999999999999 a088647h4c_xs (a088647h4c_R141.map Prod.fst) :=
  a088647h4c_rows_sound (b := (10^14)) (P := a088647h4c_P) (M19 := 9699690) (M := 223092870) (hi := 99999999999999) (w := 134474) a088647h4c_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4c_hr a088647h4c_R141 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_c142 : a088647h4c_RowsGood (10^14) a088647h4c_P 9699690 99999999999999 a088647h4c_xs (a088647h4c_R142.map Prod.fst) :=
  a088647h4c_rows_sound (b := (10^14)) (P := a088647h4c_P) (M19 := 9699690) (M := 223092870) (hi := 99999999999999) (w := 134474) a088647h4c_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4c_hr a088647h4c_R142 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_c143 : a088647h4c_RowsGood (10^14) a088647h4c_P 9699690 99999999999999 a088647h4c_xs (a088647h4c_R143.map Prod.fst) :=
  a088647h4c_rows_sound (b := (10^14)) (P := a088647h4c_P) (M19 := 9699690) (M := 223092870) (hi := 99999999999999) (w := 134474) a088647h4c_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4c_hr a088647h4c_R143 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_c144 : a088647h4c_RowsGood (10^14) a088647h4c_P 9699690 99999999999999 a088647h4c_xs (a088647h4c_R144.map Prod.fst) :=
  a088647h4c_rows_sound (b := (10^14)) (P := a088647h4c_P) (M19 := 9699690) (M := 223092870) (hi := 99999999999999) (w := 134474) a088647h4c_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4c_hr a088647h4c_R144 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_c145 : a088647h4c_RowsGood (10^14) a088647h4c_P 9699690 99999999999999 a088647h4c_xs (a088647h4c_R145.map Prod.fst) :=
  a088647h4c_rows_sound (b := (10^14)) (P := a088647h4c_P) (M19 := 9699690) (M := 223092870) (hi := 99999999999999) (w := 134474) a088647h4c_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4c_hr a088647h4c_R145 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_c146 : a088647h4c_RowsGood (10^14) a088647h4c_P 9699690 99999999999999 a088647h4c_xs (a088647h4c_R146.map Prod.fst) :=
  a088647h4c_rows_sound (b := (10^14)) (P := a088647h4c_P) (M19 := 9699690) (M := 223092870) (hi := 99999999999999) (w := 134474) a088647h4c_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4c_hr a088647h4c_R146 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_c147 : a088647h4c_RowsGood (10^14) a088647h4c_P 9699690 99999999999999 a088647h4c_xs (a088647h4c_R147.map Prod.fst) :=
  a088647h4c_rows_sound (b := (10^14)) (P := a088647h4c_P) (M19 := 9699690) (M := 223092870) (hi := 99999999999999) (w := 134474) a088647h4c_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4c_hr a088647h4c_R147 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_c148 : a088647h4c_RowsGood (10^14) a088647h4c_P 9699690 99999999999999 a088647h4c_xs (a088647h4c_R148.map Prod.fst) :=
  a088647h4c_rows_sound (b := (10^14)) (P := a088647h4c_P) (M19 := 9699690) (M := 223092870) (hi := 99999999999999) (w := 134474) a088647h4c_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4c_hr a088647h4c_R148 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_c149 : a088647h4c_RowsGood (10^14) a088647h4c_P 9699690 99999999999999 a088647h4c_xs (a088647h4c_R149.map Prod.fst) :=
  a088647h4c_rows_sound (b := (10^14)) (P := a088647h4c_P) (M19 := 9699690) (M := 223092870) (hi := 99999999999999) (w := 134474) a088647h4c_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4c_hr a088647h4c_R149 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_c150 : a088647h4c_RowsGood (10^14) a088647h4c_P 9699690 99999999999999 a088647h4c_xs (a088647h4c_R150.map Prod.fst) :=
  a088647h4c_rows_sound (b := (10^14)) (P := a088647h4c_P) (M19 := 9699690) (M := 223092870) (hi := 99999999999999) (w := 134474) a088647h4c_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4c_hr a088647h4c_R150 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_c151 : a088647h4c_RowsGood (10^14) a088647h4c_P 9699690 99999999999999 a088647h4c_xs (a088647h4c_R151.map Prod.fst) :=
  a088647h4c_rows_sound (b := (10^14)) (P := a088647h4c_P) (M19 := 9699690) (M := 223092870) (hi := 99999999999999) (w := 134474) a088647h4c_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4c_hr a088647h4c_R151 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_c152 : a088647h4c_RowsGood (10^14) a088647h4c_P 9699690 99999999999999 a088647h4c_xs (a088647h4c_R152.map Prod.fst) :=
  a088647h4c_rows_sound (b := (10^14)) (P := a088647h4c_P) (M19 := 9699690) (M := 223092870) (hi := 99999999999999) (w := 134474) a088647h4c_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4c_hr a088647h4c_R152 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_c153 : a088647h4c_RowsGood (10^14) a088647h4c_P 9699690 99999999999999 a088647h4c_xs (a088647h4c_R153.map Prod.fst) :=
  a088647h4c_rows_sound (b := (10^14)) (P := a088647h4c_P) (M19 := 9699690) (M := 223092870) (hi := 99999999999999) (w := 134474) a088647h4c_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4c_hr a088647h4c_R153 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_c154 : a088647h4c_RowsGood (10^14) a088647h4c_P 9699690 99999999999999 a088647h4c_xs (a088647h4c_R154.map Prod.fst) :=
  a088647h4c_rows_sound (b := (10^14)) (P := a088647h4c_P) (M19 := 9699690) (M := 223092870) (hi := 99999999999999) (w := 134474) a088647h4c_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4c_hr a088647h4c_R154 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_c155 : a088647h4c_RowsGood (10^14) a088647h4c_P 9699690 99999999999999 a088647h4c_xs (a088647h4c_R155.map Prod.fst) :=
  a088647h4c_rows_sound (b := (10^14)) (P := a088647h4c_P) (M19 := 9699690) (M := 223092870) (hi := 99999999999999) (w := 134474) a088647h4c_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4c_hr a088647h4c_R155 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_c156 : a088647h4c_RowsGood (10^14) a088647h4c_P 9699690 99999999999999 a088647h4c_xs (a088647h4c_R156.map Prod.fst) :=
  a088647h4c_rows_sound (b := (10^14)) (P := a088647h4c_P) (M19 := 9699690) (M := 223092870) (hi := 99999999999999) (w := 134474) a088647h4c_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4c_hr a088647h4c_R156 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_c157 : a088647h4c_RowsGood (10^14) a088647h4c_P 9699690 99999999999999 a088647h4c_xs (a088647h4c_R157.map Prod.fst) :=
  a088647h4c_rows_sound (b := (10^14)) (P := a088647h4c_P) (M19 := 9699690) (M := 223092870) (hi := 99999999999999) (w := 134474) a088647h4c_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4c_hr a088647h4c_R157 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_c158 : a088647h4c_RowsGood (10^14) a088647h4c_P 9699690 99999999999999 a088647h4c_xs (a088647h4c_R158.map Prod.fst) :=
  a088647h4c_rows_sound (b := (10^14)) (P := a088647h4c_P) (M19 := 9699690) (M := 223092870) (hi := 99999999999999) (w := 134474) a088647h4c_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4c_hr a088647h4c_R158 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_c159 : a088647h4c_RowsGood (10^14) a088647h4c_P 9699690 99999999999999 a088647h4c_xs (a088647h4c_R159.map Prod.fst) :=
  a088647h4c_rows_sound (b := (10^14)) (P := a088647h4c_P) (M19 := 9699690) (M := 223092870) (hi := 99999999999999) (w := 134474) a088647h4c_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4c_hr a088647h4c_R159 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_c160 : a088647h4c_RowsGood (10^14) a088647h4c_P 9699690 99999999999999 a088647h4c_xs (a088647h4c_R160.map Prod.fst) :=
  a088647h4c_rows_sound (b := (10^14)) (P := a088647h4c_P) (M19 := 9699690) (M := 223092870) (hi := 99999999999999) (w := 134474) a088647h4c_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4c_hr a088647h4c_R160 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_c161 : a088647h4c_RowsGood (10^14) a088647h4c_P 9699690 99999999999999 a088647h4c_xs (a088647h4c_R161.map Prod.fst) :=
  a088647h4c_rows_sound (b := (10^14)) (P := a088647h4c_P) (M19 := 9699690) (M := 223092870) (hi := 99999999999999) (w := 134474) a088647h4c_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4c_hr a088647h4c_R161 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_c162 : a088647h4c_RowsGood (10^14) a088647h4c_P 9699690 99999999999999 a088647h4c_xs (a088647h4c_R162.map Prod.fst) :=
  a088647h4c_rows_sound (b := (10^14)) (P := a088647h4c_P) (M19 := 9699690) (M := 223092870) (hi := 99999999999999) (w := 134474) a088647h4c_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4c_hr a088647h4c_R162 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_c163 : a088647h4c_RowsGood (10^14) a088647h4c_P 9699690 99999999999999 a088647h4c_xs (a088647h4c_R163.map Prod.fst) :=
  a088647h4c_rows_sound (b := (10^14)) (P := a088647h4c_P) (M19 := 9699690) (M := 223092870) (hi := 99999999999999) (w := 134474) a088647h4c_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4c_hr a088647h4c_R163 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_c164 : a088647h4c_RowsGood (10^14) a088647h4c_P 9699690 99999999999999 a088647h4c_xs (a088647h4c_R164.map Prod.fst) :=
  a088647h4c_rows_sound (b := (10^14)) (P := a088647h4c_P) (M19 := 9699690) (M := 223092870) (hi := 99999999999999) (w := 134474) a088647h4c_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4c_hr a088647h4c_R164 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_c165 : a088647h4c_RowsGood (10^14) a088647h4c_P 9699690 99999999999999 a088647h4c_xs (a088647h4c_R165.map Prod.fst) :=
  a088647h4c_rows_sound (b := (10^14)) (P := a088647h4c_P) (M19 := 9699690) (M := 223092870) (hi := 99999999999999) (w := 134474) a088647h4c_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4c_hr a088647h4c_R165 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_c166 : a088647h4c_RowsGood (10^14) a088647h4c_P 9699690 99999999999999 a088647h4c_xs (a088647h4c_R166.map Prod.fst) :=
  a088647h4c_rows_sound (b := (10^14)) (P := a088647h4c_P) (M19 := 9699690) (M := 223092870) (hi := 99999999999999) (w := 134474) a088647h4c_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4c_hr a088647h4c_R166 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_c167 : a088647h4c_RowsGood (10^14) a088647h4c_P 9699690 99999999999999 a088647h4c_xs (a088647h4c_R167.map Prod.fst) :=
  a088647h4c_rows_sound (b := (10^14)) (P := a088647h4c_P) (M19 := 9699690) (M := 223092870) (hi := 99999999999999) (w := 134474) a088647h4c_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4c_hr a088647h4c_R167 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_c168 : a088647h4c_RowsGood (10^14) a088647h4c_P 9699690 99999999999999 a088647h4c_xs (a088647h4c_R168.map Prod.fst) :=
  a088647h4c_rows_sound (b := (10^14)) (P := a088647h4c_P) (M19 := 9699690) (M := 223092870) (hi := 99999999999999) (w := 134474) a088647h4c_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4c_hr a088647h4c_R168 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_c169 : a088647h4c_RowsGood (10^14) a088647h4c_P 9699690 99999999999999 a088647h4c_xs (a088647h4c_R169.map Prod.fst) :=
  a088647h4c_rows_sound (b := (10^14)) (P := a088647h4c_P) (M19 := 9699690) (M := 223092870) (hi := 99999999999999) (w := 134474) a088647h4c_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4c_hr a088647h4c_R169 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_c170 : a088647h4c_RowsGood (10^14) a088647h4c_P 9699690 99999999999999 a088647h4c_xs (a088647h4c_R170.map Prod.fst) :=
  a088647h4c_rows_sound (b := (10^14)) (P := a088647h4c_P) (M19 := 9699690) (M := 223092870) (hi := 99999999999999) (w := 134474) a088647h4c_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4c_hr a088647h4c_R170 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_c171 : a088647h4c_RowsGood (10^14) a088647h4c_P 9699690 99999999999999 a088647h4c_xs (a088647h4c_R171.map Prod.fst) :=
  a088647h4c_rows_sound (b := (10^14)) (P := a088647h4c_P) (M19 := 9699690) (M := 223092870) (hi := 99999999999999) (w := 134474) a088647h4c_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4c_hr a088647h4c_R171 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_c172 : a088647h4c_RowsGood (10^14) a088647h4c_P 9699690 99999999999999 a088647h4c_xs (a088647h4c_R172.map Prod.fst) :=
  a088647h4c_rows_sound (b := (10^14)) (P := a088647h4c_P) (M19 := 9699690) (M := 223092870) (hi := 99999999999999) (w := 134474) a088647h4c_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4c_hr a088647h4c_R172 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_c173 : a088647h4c_RowsGood (10^14) a088647h4c_P 9699690 99999999999999 a088647h4c_xs (a088647h4c_R173.map Prod.fst) :=
  a088647h4c_rows_sound (b := (10^14)) (P := a088647h4c_P) (M19 := 9699690) (M := 223092870) (hi := 99999999999999) (w := 134474) a088647h4c_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4c_hr a088647h4c_R173 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_c174 : a088647h4c_RowsGood (10^14) a088647h4c_P 9699690 99999999999999 a088647h4c_xs (a088647h4c_R174.map Prod.fst) :=
  a088647h4c_rows_sound (b := (10^14)) (P := a088647h4c_P) (M19 := 9699690) (M := 223092870) (hi := 99999999999999) (w := 134474) a088647h4c_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4c_hr a088647h4c_R174 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_c175 : a088647h4c_RowsGood (10^14) a088647h4c_P 9699690 99999999999999 a088647h4c_xs (a088647h4c_R175.map Prod.fst) :=
  a088647h4c_rows_sound (b := (10^14)) (P := a088647h4c_P) (M19 := 9699690) (M := 223092870) (hi := 99999999999999) (w := 134474) a088647h4c_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4c_hr a088647h4c_R175 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_c176 : a088647h4c_RowsGood (10^14) a088647h4c_P 9699690 99999999999999 a088647h4c_xs (a088647h4c_R176.map Prod.fst) :=
  a088647h4c_rows_sound (b := (10^14)) (P := a088647h4c_P) (M19 := 9699690) (M := 223092870) (hi := 99999999999999) (w := 134474) a088647h4c_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4c_hr a088647h4c_R176 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_c177 : a088647h4c_RowsGood (10^14) a088647h4c_P 9699690 99999999999999 a088647h4c_xs (a088647h4c_R177.map Prod.fst) :=
  a088647h4c_rows_sound (b := (10^14)) (P := a088647h4c_P) (M19 := 9699690) (M := 223092870) (hi := 99999999999999) (w := 134474) a088647h4c_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4c_hr a088647h4c_R177 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_c178 : a088647h4c_RowsGood (10^14) a088647h4c_P 9699690 99999999999999 a088647h4c_xs (a088647h4c_R178.map Prod.fst) :=
  a088647h4c_rows_sound (b := (10^14)) (P := a088647h4c_P) (M19 := 9699690) (M := 223092870) (hi := 99999999999999) (w := 134474) a088647h4c_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4c_hr a088647h4c_R178 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_c179 : a088647h4c_RowsGood (10^14) a088647h4c_P 9699690 99999999999999 a088647h4c_xs (a088647h4c_R179.map Prod.fst) :=
  a088647h4c_rows_sound (b := (10^14)) (P := a088647h4c_P) (M19 := 9699690) (M := 223092870) (hi := 99999999999999) (w := 134474) a088647h4c_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4c_hr a088647h4c_R179 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_c180 : a088647h4c_RowsGood (10^14) a088647h4c_P 9699690 99999999999999 a088647h4c_xs (a088647h4c_R180.map Prod.fst) :=
  a088647h4c_rows_sound (b := (10^14)) (P := a088647h4c_P) (M19 := 9699690) (M := 223092870) (hi := 99999999999999) (w := 134474) a088647h4c_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4c_hr a088647h4c_R180 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_c181 : a088647h4c_RowsGood (10^14) a088647h4c_P 9699690 99999999999999 a088647h4c_xs (a088647h4c_R181.map Prod.fst) :=
  a088647h4c_rows_sound (b := (10^14)) (P := a088647h4c_P) (M19 := 9699690) (M := 223092870) (hi := 99999999999999) (w := 134474) a088647h4c_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4c_hr a088647h4c_R181 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_c182 : a088647h4c_RowsGood (10^14) a088647h4c_P 9699690 99999999999999 a088647h4c_xs (a088647h4c_R182.map Prod.fst) :=
  a088647h4c_rows_sound (b := (10^14)) (P := a088647h4c_P) (M19 := 9699690) (M := 223092870) (hi := 99999999999999) (w := 134474) a088647h4c_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4c_hr a088647h4c_R182 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_c183 : a088647h4c_RowsGood (10^14) a088647h4c_P 9699690 99999999999999 a088647h4c_xs (a088647h4c_R183.map Prod.fst) :=
  a088647h4c_rows_sound (b := (10^14)) (P := a088647h4c_P) (M19 := 9699690) (M := 223092870) (hi := 99999999999999) (w := 134474) a088647h4c_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4c_hr a088647h4c_R183 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_c184 : a088647h4c_RowsGood (10^14) a088647h4c_P 9699690 99999999999999 a088647h4c_xs (a088647h4c_R184.map Prod.fst) :=
  a088647h4c_rows_sound (b := (10^14)) (P := a088647h4c_P) (M19 := 9699690) (M := 223092870) (hi := 99999999999999) (w := 134474) a088647h4c_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4c_hr a088647h4c_R184 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_c185 : a088647h4c_RowsGood (10^14) a088647h4c_P 9699690 99999999999999 a088647h4c_xs (a088647h4c_R185.map Prod.fst) :=
  a088647h4c_rows_sound (b := (10^14)) (P := a088647h4c_P) (M19 := 9699690) (M := 223092870) (hi := 99999999999999) (w := 134474) a088647h4c_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4c_hr a088647h4c_R185 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_c186 : a088647h4c_RowsGood (10^14) a088647h4c_P 9699690 99999999999999 a088647h4c_xs (a088647h4c_R186.map Prod.fst) :=
  a088647h4c_rows_sound (b := (10^14)) (P := a088647h4c_P) (M19 := 9699690) (M := 223092870) (hi := 99999999999999) (w := 134474) a088647h4c_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4c_hr a088647h4c_R186 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_c187 : a088647h4c_RowsGood (10^14) a088647h4c_P 9699690 99999999999999 a088647h4c_xs (a088647h4c_R187.map Prod.fst) :=
  a088647h4c_rows_sound (b := (10^14)) (P := a088647h4c_P) (M19 := 9699690) (M := 223092870) (hi := 99999999999999) (w := 134474) a088647h4c_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4c_hr a088647h4c_R187 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_c188 : a088647h4c_RowsGood (10^14) a088647h4c_P 9699690 99999999999999 a088647h4c_xs (a088647h4c_R188.map Prod.fst) :=
  a088647h4c_rows_sound (b := (10^14)) (P := a088647h4c_P) (M19 := 9699690) (M := 223092870) (hi := 99999999999999) (w := 134474) a088647h4c_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4c_hr a088647h4c_R188 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_c189 : a088647h4c_RowsGood (10^14) a088647h4c_P 9699690 99999999999999 a088647h4c_xs (a088647h4c_R189.map Prod.fst) :=
  a088647h4c_rows_sound (b := (10^14)) (P := a088647h4c_P) (M19 := 9699690) (M := 223092870) (hi := 99999999999999) (w := 134474) a088647h4c_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4c_hr a088647h4c_R189 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_c190 : a088647h4c_RowsGood (10^14) a088647h4c_P 9699690 99999999999999 a088647h4c_xs (a088647h4c_R190.map Prod.fst) :=
  a088647h4c_rows_sound (b := (10^14)) (P := a088647h4c_P) (M19 := 9699690) (M := 223092870) (hi := 99999999999999) (w := 134474) a088647h4c_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4c_hr a088647h4c_R190 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_c191 : a088647h4c_RowsGood (10^14) a088647h4c_P 9699690 99999999999999 a088647h4c_xs (a088647h4c_R191.map Prod.fst) :=
  a088647h4c_rows_sound (b := (10^14)) (P := a088647h4c_P) (M19 := 9699690) (M := 223092870) (hi := 99999999999999) (w := 134474) a088647h4c_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4c_hr a088647h4c_R191 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_c192 : a088647h4c_RowsGood (10^14) a088647h4c_P 9699690 99999999999999 a088647h4c_xs (a088647h4c_R192.map Prod.fst) :=
  a088647h4c_rows_sound (b := (10^14)) (P := a088647h4c_P) (M19 := 9699690) (M := 223092870) (hi := 99999999999999) (w := 134474) a088647h4c_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4c_hr a088647h4c_R192 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_c193 : a088647h4c_RowsGood (10^14) a088647h4c_P 9699690 99999999999999 a088647h4c_xs (a088647h4c_R193.map Prod.fst) :=
  a088647h4c_rows_sound (b := (10^14)) (P := a088647h4c_P) (M19 := 9699690) (M := 223092870) (hi := 99999999999999) (w := 134474) a088647h4c_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4c_hr a088647h4c_R193 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_c194 : a088647h4c_RowsGood (10^14) a088647h4c_P 9699690 99999999999999 a088647h4c_xs (a088647h4c_R194.map Prod.fst) :=
  a088647h4c_rows_sound (b := (10^14)) (P := a088647h4c_P) (M19 := 9699690) (M := 223092870) (hi := 99999999999999) (w := 134474) a088647h4c_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4c_hr a088647h4c_R194 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_c195 : a088647h4c_RowsGood (10^14) a088647h4c_P 9699690 99999999999999 a088647h4c_xs (a088647h4c_R195.map Prod.fst) :=
  a088647h4c_rows_sound (b := (10^14)) (P := a088647h4c_P) (M19 := 9699690) (M := 223092870) (hi := 99999999999999) (w := 134474) a088647h4c_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4c_hr a088647h4c_R195 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_c196 : a088647h4c_RowsGood (10^14) a088647h4c_P 9699690 99999999999999 a088647h4c_xs (a088647h4c_R196.map Prod.fst) :=
  a088647h4c_rows_sound (b := (10^14)) (P := a088647h4c_P) (M19 := 9699690) (M := 223092870) (hi := 99999999999999) (w := 134474) a088647h4c_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4c_hr a088647h4c_R196 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_c197 : a088647h4c_RowsGood (10^14) a088647h4c_P 9699690 99999999999999 a088647h4c_xs (a088647h4c_R197.map Prod.fst) :=
  a088647h4c_rows_sound (b := (10^14)) (P := a088647h4c_P) (M19 := 9699690) (M := 223092870) (hi := 99999999999999) (w := 134474) a088647h4c_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4c_hr a088647h4c_R197 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_c198 : a088647h4c_RowsGood (10^14) a088647h4c_P 9699690 99999999999999 a088647h4c_xs (a088647h4c_R198.map Prod.fst) :=
  a088647h4c_rows_sound (b := (10^14)) (P := a088647h4c_P) (M19 := 9699690) (M := 223092870) (hi := 99999999999999) (w := 134474) a088647h4c_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4c_hr a088647h4c_R198 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_c199 : a088647h4c_RowsGood (10^14) a088647h4c_P 9699690 99999999999999 a088647h4c_xs (a088647h4c_R199.map Prod.fst) :=
  a088647h4c_rows_sound (b := (10^14)) (P := a088647h4c_P) (M19 := 9699690) (M := 223092870) (hi := 99999999999999) (w := 134474) a088647h4c_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4c_hr a088647h4c_R199 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_c200 : a088647h4c_RowsGood (10^14) a088647h4c_P 9699690 99999999999999 a088647h4c_xs (a088647h4c_R200.map Prod.fst) :=
  a088647h4c_rows_sound (b := (10^14)) (P := a088647h4c_P) (M19 := 9699690) (M := 223092870) (hi := 99999999999999) (w := 134474) a088647h4c_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4c_hr a088647h4c_R200 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_c201 : a088647h4c_RowsGood (10^14) a088647h4c_P 9699690 99999999999999 a088647h4c_xs (a088647h4c_R201.map Prod.fst) :=
  a088647h4c_rows_sound (b := (10^14)) (P := a088647h4c_P) (M19 := 9699690) (M := 223092870) (hi := 99999999999999) (w := 134474) a088647h4c_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4c_hr a088647h4c_R201 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_c202 : a088647h4c_RowsGood (10^14) a088647h4c_P 9699690 99999999999999 a088647h4c_xs (a088647h4c_R202.map Prod.fst) :=
  a088647h4c_rows_sound (b := (10^14)) (P := a088647h4c_P) (M19 := 9699690) (M := 223092870) (hi := 99999999999999) (w := 134474) a088647h4c_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4c_hr a088647h4c_R202 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_c203 : a088647h4c_RowsGood (10^14) a088647h4c_P 9699690 99999999999999 a088647h4c_xs (a088647h4c_R203.map Prod.fst) :=
  a088647h4c_rows_sound (b := (10^14)) (P := a088647h4c_P) (M19 := 9699690) (M := 223092870) (hi := 99999999999999) (w := 134474) a088647h4c_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4c_hr a088647h4c_R203 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_c204 : a088647h4c_RowsGood (10^14) a088647h4c_P 9699690 99999999999999 a088647h4c_xs (a088647h4c_R204.map Prod.fst) :=
  a088647h4c_rows_sound (b := (10^14)) (P := a088647h4c_P) (M19 := 9699690) (M := 223092870) (hi := 99999999999999) (w := 134474) a088647h4c_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4c_hr a088647h4c_R204 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_c205 : a088647h4c_RowsGood (10^14) a088647h4c_P 9699690 99999999999999 a088647h4c_xs (a088647h4c_R205.map Prod.fst) :=
  a088647h4c_rows_sound (b := (10^14)) (P := a088647h4c_P) (M19 := 9699690) (M := 223092870) (hi := 99999999999999) (w := 134474) a088647h4c_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4c_hr a088647h4c_R205 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_c206 : a088647h4c_RowsGood (10^14) a088647h4c_P 9699690 99999999999999 a088647h4c_xs (a088647h4c_R206.map Prod.fst) :=
  a088647h4c_rows_sound (b := (10^14)) (P := a088647h4c_P) (M19 := 9699690) (M := 223092870) (hi := 99999999999999) (w := 134474) a088647h4c_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4c_hr a088647h4c_R206 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_c207 : a088647h4c_RowsGood (10^14) a088647h4c_P 9699690 99999999999999 a088647h4c_xs (a088647h4c_R207.map Prod.fst) :=
  a088647h4c_rows_sound (b := (10^14)) (P := a088647h4c_P) (M19 := 9699690) (M := 223092870) (hi := 99999999999999) (w := 134474) a088647h4c_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4c_hr a088647h4c_R207 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_c208 : a088647h4c_RowsGood (10^14) a088647h4c_P 9699690 99999999999999 a088647h4c_xs (a088647h4c_R208.map Prod.fst) :=
  a088647h4c_rows_sound (b := (10^14)) (P := a088647h4c_P) (M19 := 9699690) (M := 223092870) (hi := 99999999999999) (w := 134474) a088647h4c_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4c_hr a088647h4c_R208 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_c209 : a088647h4c_RowsGood (10^14) a088647h4c_P 9699690 99999999999999 a088647h4c_xs (a088647h4c_R209.map Prod.fst) :=
  a088647h4c_rows_sound (b := (10^14)) (P := a088647h4c_P) (M19 := 9699690) (M := 223092870) (hi := 99999999999999) (w := 134474) a088647h4c_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4c_hr a088647h4c_R209 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_c210 : a088647h4c_RowsGood (10^14) a088647h4c_P 9699690 99999999999999 a088647h4c_xs (a088647h4c_R210.map Prod.fst) :=
  a088647h4c_rows_sound (b := (10^14)) (P := a088647h4c_P) (M19 := 9699690) (M := 223092870) (hi := 99999999999999) (w := 134474) a088647h4c_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4c_hr a088647h4c_R210 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_c211 : a088647h4c_RowsGood (10^14) a088647h4c_P 9699690 99999999999999 a088647h4c_xs (a088647h4c_R211.map Prod.fst) :=
  a088647h4c_rows_sound (b := (10^14)) (P := a088647h4c_P) (M19 := 9699690) (M := 223092870) (hi := 99999999999999) (w := 134474) a088647h4c_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4c_hr a088647h4c_R211 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_c212 : a088647h4c_RowsGood (10^14) a088647h4c_P 9699690 99999999999999 a088647h4c_xs (a088647h4c_R212.map Prod.fst) :=
  a088647h4c_rows_sound (b := (10^14)) (P := a088647h4c_P) (M19 := 9699690) (M := 223092870) (hi := 99999999999999) (w := 134474) a088647h4c_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4c_hr a088647h4c_R212 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_c213 : a088647h4c_RowsGood (10^14) a088647h4c_P 9699690 99999999999999 a088647h4c_xs (a088647h4c_R213.map Prod.fst) :=
  a088647h4c_rows_sound (b := (10^14)) (P := a088647h4c_P) (M19 := 9699690) (M := 223092870) (hi := 99999999999999) (w := 134474) a088647h4c_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4c_hr a088647h4c_R213 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_c214 : a088647h4c_RowsGood (10^14) a088647h4c_P 9699690 99999999999999 a088647h4c_xs (a088647h4c_R214.map Prod.fst) :=
  a088647h4c_rows_sound (b := (10^14)) (P := a088647h4c_P) (M19 := 9699690) (M := 223092870) (hi := 99999999999999) (w := 134474) a088647h4c_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4c_hr a088647h4c_R214 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_c215 : a088647h4c_RowsGood (10^14) a088647h4c_P 9699690 99999999999999 a088647h4c_xs (a088647h4c_R215.map Prod.fst) :=
  a088647h4c_rows_sound (b := (10^14)) (P := a088647h4c_P) (M19 := 9699690) (M := 223092870) (hi := 99999999999999) (w := 134474) a088647h4c_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4c_hr a088647h4c_R215 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_c216 : a088647h4c_RowsGood (10^14) a088647h4c_P 9699690 99999999999999 a088647h4c_xs (a088647h4c_R216.map Prod.fst) :=
  a088647h4c_rows_sound (b := (10^14)) (P := a088647h4c_P) (M19 := 9699690) (M := 223092870) (hi := 99999999999999) (w := 134474) a088647h4c_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4c_hr a088647h4c_R216 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_c217 : a088647h4c_RowsGood (10^14) a088647h4c_P 9699690 99999999999999 a088647h4c_xs (a088647h4c_R217.map Prod.fst) :=
  a088647h4c_rows_sound (b := (10^14)) (P := a088647h4c_P) (M19 := 9699690) (M := 223092870) (hi := 99999999999999) (w := 134474) a088647h4c_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4c_hr a088647h4c_R217 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_c218 : a088647h4c_RowsGood (10^14) a088647h4c_P 9699690 99999999999999 a088647h4c_xs (a088647h4c_R218.map Prod.fst) :=
  a088647h4c_rows_sound (b := (10^14)) (P := a088647h4c_P) (M19 := 9699690) (M := 223092870) (hi := 99999999999999) (w := 134474) a088647h4c_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4c_hr a088647h4c_R218 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_c219 : a088647h4c_RowsGood (10^14) a088647h4c_P 9699690 99999999999999 a088647h4c_xs (a088647h4c_R219.map Prod.fst) :=
  a088647h4c_rows_sound (b := (10^14)) (P := a088647h4c_P) (M19 := 9699690) (M := 223092870) (hi := 99999999999999) (w := 134474) a088647h4c_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4c_hr a088647h4c_R219 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_c220 : a088647h4c_RowsGood (10^14) a088647h4c_P 9699690 99999999999999 a088647h4c_xs (a088647h4c_R220.map Prod.fst) :=
  a088647h4c_rows_sound (b := (10^14)) (P := a088647h4c_P) (M19 := 9699690) (M := 223092870) (hi := 99999999999999) (w := 134474) a088647h4c_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4c_hr a088647h4c_R220 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_c221 : a088647h4c_RowsGood (10^14) a088647h4c_P 9699690 99999999999999 a088647h4c_xs (a088647h4c_R221.map Prod.fst) :=
  a088647h4c_rows_sound (b := (10^14)) (P := a088647h4c_P) (M19 := 9699690) (M := 223092870) (hi := 99999999999999) (w := 134474) a088647h4c_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4c_hr a088647h4c_R221 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_c222 : a088647h4c_RowsGood (10^14) a088647h4c_P 9699690 99999999999999 a088647h4c_xs (a088647h4c_R222.map Prod.fst) :=
  a088647h4c_rows_sound (b := (10^14)) (P := a088647h4c_P) (M19 := 9699690) (M := 223092870) (hi := 99999999999999) (w := 134474) a088647h4c_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4c_hr a088647h4c_R222 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_c223 : a088647h4c_RowsGood (10^14) a088647h4c_P 9699690 99999999999999 a088647h4c_xs (a088647h4c_R223.map Prod.fst) :=
  a088647h4c_rows_sound (b := (10^14)) (P := a088647h4c_P) (M19 := 9699690) (M := 223092870) (hi := 99999999999999) (w := 134474) a088647h4c_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4c_hr a088647h4c_R223 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_c224 : a088647h4c_RowsGood (10^14) a088647h4c_P 9699690 99999999999999 a088647h4c_xs (a088647h4c_R224.map Prod.fst) :=
  a088647h4c_rows_sound (b := (10^14)) (P := a088647h4c_P) (M19 := 9699690) (M := 223092870) (hi := 99999999999999) (w := 134474) a088647h4c_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4c_hr a088647h4c_R224 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_c225 : a088647h4c_RowsGood (10^14) a088647h4c_P 9699690 99999999999999 a088647h4c_xs (a088647h4c_R225.map Prod.fst) :=
  a088647h4c_rows_sound (b := (10^14)) (P := a088647h4c_P) (M19 := 9699690) (M := 223092870) (hi := 99999999999999) (w := 134474) a088647h4c_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4c_hr a088647h4c_R225 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_c226 : a088647h4c_RowsGood (10^14) a088647h4c_P 9699690 99999999999999 a088647h4c_xs (a088647h4c_R226.map Prod.fst) :=
  a088647h4c_rows_sound (b := (10^14)) (P := a088647h4c_P) (M19 := 9699690) (M := 223092870) (hi := 99999999999999) (w := 134474) a088647h4c_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4c_hr a088647h4c_R226 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_c227 : a088647h4c_RowsGood (10^14) a088647h4c_P 9699690 99999999999999 a088647h4c_xs (a088647h4c_R227.map Prod.fst) :=
  a088647h4c_rows_sound (b := (10^14)) (P := a088647h4c_P) (M19 := 9699690) (M := 223092870) (hi := 99999999999999) (w := 134474) a088647h4c_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4c_hr a088647h4c_R227 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_c228 : a088647h4c_RowsGood (10^14) a088647h4c_P 9699690 99999999999999 a088647h4c_xs (a088647h4c_R228.map Prod.fst) :=
  a088647h4c_rows_sound (b := (10^14)) (P := a088647h4c_P) (M19 := 9699690) (M := 223092870) (hi := 99999999999999) (w := 134474) a088647h4c_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4c_hr a088647h4c_R228 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_c229 : a088647h4c_RowsGood (10^14) a088647h4c_P 9699690 99999999999999 a088647h4c_xs (a088647h4c_R229.map Prod.fst) :=
  a088647h4c_rows_sound (b := (10^14)) (P := a088647h4c_P) (M19 := 9699690) (M := 223092870) (hi := 99999999999999) (w := 134474) a088647h4c_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4c_hr a088647h4c_R229 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_c230 : a088647h4c_RowsGood (10^14) a088647h4c_P 9699690 99999999999999 a088647h4c_xs (a088647h4c_R230.map Prod.fst) :=
  a088647h4c_rows_sound (b := (10^14)) (P := a088647h4c_P) (M19 := 9699690) (M := 223092870) (hi := 99999999999999) (w := 134474) a088647h4c_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4c_hr a088647h4c_R230 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_c231 : a088647h4c_RowsGood (10^14) a088647h4c_P 9699690 99999999999999 a088647h4c_xs (a088647h4c_R231.map Prod.fst) :=
  a088647h4c_rows_sound (b := (10^14)) (P := a088647h4c_P) (M19 := 9699690) (M := 223092870) (hi := 99999999999999) (w := 134474) a088647h4c_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4c_hr a088647h4c_R231 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_c232 : a088647h4c_RowsGood (10^14) a088647h4c_P 9699690 99999999999999 a088647h4c_xs (a088647h4c_R232.map Prod.fst) :=
  a088647h4c_rows_sound (b := (10^14)) (P := a088647h4c_P) (M19 := 9699690) (M := 223092870) (hi := 99999999999999) (w := 134474) a088647h4c_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4c_hr a088647h4c_R232 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_c233 : a088647h4c_RowsGood (10^14) a088647h4c_P 9699690 99999999999999 a088647h4c_xs (a088647h4c_R233.map Prod.fst) :=
  a088647h4c_rows_sound (b := (10^14)) (P := a088647h4c_P) (M19 := 9699690) (M := 223092870) (hi := 99999999999999) (w := 134474) a088647h4c_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4c_hr a088647h4c_R233 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_c234 : a088647h4c_RowsGood (10^14) a088647h4c_P 9699690 99999999999999 a088647h4c_xs (a088647h4c_R234.map Prod.fst) :=
  a088647h4c_rows_sound (b := (10^14)) (P := a088647h4c_P) (M19 := 9699690) (M := 223092870) (hi := 99999999999999) (w := 134474) a088647h4c_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4c_hr a088647h4c_R234 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_c235 : a088647h4c_RowsGood (10^14) a088647h4c_P 9699690 99999999999999 a088647h4c_xs (a088647h4c_R235.map Prod.fst) :=
  a088647h4c_rows_sound (b := (10^14)) (P := a088647h4c_P) (M19 := 9699690) (M := 223092870) (hi := 99999999999999) (w := 134474) a088647h4c_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4c_hr a088647h4c_R235 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_c236 : a088647h4c_RowsGood (10^14) a088647h4c_P 9699690 99999999999999 a088647h4c_xs (a088647h4c_R236.map Prod.fst) :=
  a088647h4c_rows_sound (b := (10^14)) (P := a088647h4c_P) (M19 := 9699690) (M := 223092870) (hi := 99999999999999) (w := 134474) a088647h4c_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4c_hr a088647h4c_R236 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_c237 : a088647h4c_RowsGood (10^14) a088647h4c_P 9699690 99999999999999 a088647h4c_xs (a088647h4c_R237.map Prod.fst) :=
  a088647h4c_rows_sound (b := (10^14)) (P := a088647h4c_P) (M19 := 9699690) (M := 223092870) (hi := 99999999999999) (w := 134474) a088647h4c_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4c_hr a088647h4c_R237 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_c238 : a088647h4c_RowsGood (10^14) a088647h4c_P 9699690 99999999999999 a088647h4c_xs (a088647h4c_R238.map Prod.fst) :=
  a088647h4c_rows_sound (b := (10^14)) (P := a088647h4c_P) (M19 := 9699690) (M := 223092870) (hi := 99999999999999) (w := 134474) a088647h4c_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4c_hr a088647h4c_R238 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_c239 : a088647h4c_RowsGood (10^14) a088647h4c_P 9699690 99999999999999 a088647h4c_xs (a088647h4c_R239.map Prod.fst) :=
  a088647h4c_rows_sound (b := (10^14)) (P := a088647h4c_P) (M19 := 9699690) (M := 223092870) (hi := 99999999999999) (w := 134474) a088647h4c_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4c_hr a088647h4c_R239 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_c240 : a088647h4c_RowsGood (10^14) a088647h4c_P 9699690 99999999999999 a088647h4c_xs (a088647h4c_R240.map Prod.fst) :=
  a088647h4c_rows_sound (b := (10^14)) (P := a088647h4c_P) (M19 := 9699690) (M := 223092870) (hi := 99999999999999) (w := 134474) a088647h4c_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4c_hr a088647h4c_R240 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_c241 : a088647h4c_RowsGood (10^14) a088647h4c_P 9699690 99999999999999 a088647h4c_xs (a088647h4c_R241.map Prod.fst) :=
  a088647h4c_rows_sound (b := (10^14)) (P := a088647h4c_P) (M19 := 9699690) (M := 223092870) (hi := 99999999999999) (w := 134474) a088647h4c_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4c_hr a088647h4c_R241 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_c242 : a088647h4c_RowsGood (10^14) a088647h4c_P 9699690 99999999999999 a088647h4c_xs (a088647h4c_R242.map Prod.fst) :=
  a088647h4c_rows_sound (b := (10^14)) (P := a088647h4c_P) (M19 := 9699690) (M := 223092870) (hi := 99999999999999) (w := 134474) a088647h4c_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4c_hr a088647h4c_R242 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_c243 : a088647h4c_RowsGood (10^14) a088647h4c_P 9699690 99999999999999 a088647h4c_xs (a088647h4c_R243.map Prod.fst) :=
  a088647h4c_rows_sound (b := (10^14)) (P := a088647h4c_P) (M19 := 9699690) (M := 223092870) (hi := 99999999999999) (w := 134474) a088647h4c_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4c_hr a088647h4c_R243 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_c244 : a088647h4c_RowsGood (10^14) a088647h4c_P 9699690 99999999999999 a088647h4c_xs (a088647h4c_R244.map Prod.fst) :=
  a088647h4c_rows_sound (b := (10^14)) (P := a088647h4c_P) (M19 := 9699690) (M := 223092870) (hi := 99999999999999) (w := 134474) a088647h4c_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4c_hr a088647h4c_R244 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_c245 : a088647h4c_RowsGood (10^14) a088647h4c_P 9699690 99999999999999 a088647h4c_xs (a088647h4c_R245.map Prod.fst) :=
  a088647h4c_rows_sound (b := (10^14)) (P := a088647h4c_P) (M19 := 9699690) (M := 223092870) (hi := 99999999999999) (w := 134474) a088647h4c_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4c_hr a088647h4c_R245 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_c246 : a088647h4c_RowsGood (10^14) a088647h4c_P 9699690 99999999999999 a088647h4c_xs (a088647h4c_R246.map Prod.fst) :=
  a088647h4c_rows_sound (b := (10^14)) (P := a088647h4c_P) (M19 := 9699690) (M := 223092870) (hi := 99999999999999) (w := 134474) a088647h4c_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4c_hr a088647h4c_R246 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_c247 : a088647h4c_RowsGood (10^14) a088647h4c_P 9699690 99999999999999 a088647h4c_xs (a088647h4c_R247.map Prod.fst) :=
  a088647h4c_rows_sound (b := (10^14)) (P := a088647h4c_P) (M19 := 9699690) (M := 223092870) (hi := 99999999999999) (w := 134474) a088647h4c_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4c_hr a088647h4c_R247 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_c248 : a088647h4c_RowsGood (10^14) a088647h4c_P 9699690 99999999999999 a088647h4c_xs (a088647h4c_R248.map Prod.fst) :=
  a088647h4c_rows_sound (b := (10^14)) (P := a088647h4c_P) (M19 := 9699690) (M := 223092870) (hi := 99999999999999) (w := 134474) a088647h4c_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4c_hr a088647h4c_R248 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_c249 : a088647h4c_RowsGood (10^14) a088647h4c_P 9699690 99999999999999 a088647h4c_xs (a088647h4c_R249.map Prod.fst) :=
  a088647h4c_rows_sound (b := (10^14)) (P := a088647h4c_P) (M19 := 9699690) (M := 223092870) (hi := 99999999999999) (w := 134474) a088647h4c_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4c_hr a088647h4c_R249 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_c250 : a088647h4c_RowsGood (10^14) a088647h4c_P 9699690 99999999999999 a088647h4c_xs (a088647h4c_R250.map Prod.fst) :=
  a088647h4c_rows_sound (b := (10^14)) (P := a088647h4c_P) (M19 := 9699690) (M := 223092870) (hi := 99999999999999) (w := 134474) a088647h4c_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4c_hr a088647h4c_R250 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_c251 : a088647h4c_RowsGood (10^14) a088647h4c_P 9699690 99999999999999 a088647h4c_xs (a088647h4c_R251.map Prod.fst) :=
  a088647h4c_rows_sound (b := (10^14)) (P := a088647h4c_P) (M19 := 9699690) (M := 223092870) (hi := 99999999999999) (w := 134474) a088647h4c_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4c_hr a088647h4c_R251 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_c252 : a088647h4c_RowsGood (10^14) a088647h4c_P 9699690 99999999999999 a088647h4c_xs (a088647h4c_R252.map Prod.fst) :=
  a088647h4c_rows_sound (b := (10^14)) (P := a088647h4c_P) (M19 := 9699690) (M := 223092870) (hi := 99999999999999) (w := 134474) a088647h4c_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4c_hr a088647h4c_R252 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_c253 : a088647h4c_RowsGood (10^14) a088647h4c_P 9699690 99999999999999 a088647h4c_xs (a088647h4c_R253.map Prod.fst) :=
  a088647h4c_rows_sound (b := (10^14)) (P := a088647h4c_P) (M19 := 9699690) (M := 223092870) (hi := 99999999999999) (w := 134474) a088647h4c_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4c_hr a088647h4c_R253 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_c254 : a088647h4c_RowsGood (10^14) a088647h4c_P 9699690 99999999999999 a088647h4c_xs (a088647h4c_R254.map Prod.fst) :=
  a088647h4c_rows_sound (b := (10^14)) (P := a088647h4c_P) (M19 := 9699690) (M := 223092870) (hi := 99999999999999) (w := 134474) a088647h4c_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4c_hr a088647h4c_R254 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_c255 : a088647h4c_RowsGood (10^14) a088647h4c_P 9699690 99999999999999 a088647h4c_xs (a088647h4c_R255.map Prod.fst) :=
  a088647h4c_rows_sound (b := (10^14)) (P := a088647h4c_P) (M19 := 9699690) (M := 223092870) (hi := 99999999999999) (w := 134474) a088647h4c_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4c_hr a088647h4c_R255 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_c256 : a088647h4c_RowsGood (10^14) a088647h4c_P 9699690 99999999999999 a088647h4c_xs (a088647h4c_R256.map Prod.fst) :=
  a088647h4c_rows_sound (b := (10^14)) (P := a088647h4c_P) (M19 := 9699690) (M := 223092870) (hi := 99999999999999) (w := 134474) a088647h4c_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4c_hr a088647h4c_R256 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_c257 : a088647h4c_RowsGood (10^14) a088647h4c_P 9699690 99999999999999 a088647h4c_xs (a088647h4c_R257.map Prod.fst) :=
  a088647h4c_rows_sound (b := (10^14)) (P := a088647h4c_P) (M19 := 9699690) (M := 223092870) (hi := 99999999999999) (w := 134474) a088647h4c_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4c_hr a088647h4c_R257 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_c258 : a088647h4c_RowsGood (10^14) a088647h4c_P 9699690 99999999999999 a088647h4c_xs (a088647h4c_R258.map Prod.fst) :=
  a088647h4c_rows_sound (b := (10^14)) (P := a088647h4c_P) (M19 := 9699690) (M := 223092870) (hi := 99999999999999) (w := 134474) a088647h4c_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4c_hr a088647h4c_R258 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_c259 : a088647h4c_RowsGood (10^14) a088647h4c_P 9699690 99999999999999 a088647h4c_xs (a088647h4c_R259.map Prod.fst) :=
  a088647h4c_rows_sound (b := (10^14)) (P := a088647h4c_P) (M19 := 9699690) (M := 223092870) (hi := 99999999999999) (w := 134474) a088647h4c_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4c_hr a088647h4c_R259 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_c260 : a088647h4c_RowsGood (10^14) a088647h4c_P 9699690 99999999999999 a088647h4c_xs (a088647h4c_R260.map Prod.fst) :=
  a088647h4c_rows_sound (b := (10^14)) (P := a088647h4c_P) (M19 := 9699690) (M := 223092870) (hi := 99999999999999) (w := 134474) a088647h4c_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4c_hr a088647h4c_R260 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_c261 : a088647h4c_RowsGood (10^14) a088647h4c_P 9699690 99999999999999 a088647h4c_xs (a088647h4c_R261.map Prod.fst) :=
  a088647h4c_rows_sound (b := (10^14)) (P := a088647h4c_P) (M19 := 9699690) (M := 223092870) (hi := 99999999999999) (w := 134474) a088647h4c_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4c_hr a088647h4c_R261 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_c262 : a088647h4c_RowsGood (10^14) a088647h4c_P 9699690 99999999999999 a088647h4c_xs (a088647h4c_R262.map Prod.fst) :=
  a088647h4c_rows_sound (b := (10^14)) (P := a088647h4c_P) (M19 := 9699690) (M := 223092870) (hi := 99999999999999) (w := 134474) a088647h4c_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4c_hr a088647h4c_R262 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_c263 : a088647h4c_RowsGood (10^14) a088647h4c_P 9699690 99999999999999 a088647h4c_xs (a088647h4c_R263.map Prod.fst) :=
  a088647h4c_rows_sound (b := (10^14)) (P := a088647h4c_P) (M19 := 9699690) (M := 223092870) (hi := 99999999999999) (w := 134474) a088647h4c_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4c_hr a088647h4c_R263 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_c264 : a088647h4c_RowsGood (10^14) a088647h4c_P 9699690 99999999999999 a088647h4c_xs (a088647h4c_R264.map Prod.fst) :=
  a088647h4c_rows_sound (b := (10^14)) (P := a088647h4c_P) (M19 := 9699690) (M := 223092870) (hi := 99999999999999) (w := 134474) a088647h4c_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4c_hr a088647h4c_R264 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_c265 : a088647h4c_RowsGood (10^14) a088647h4c_P 9699690 99999999999999 a088647h4c_xs (a088647h4c_R265.map Prod.fst) :=
  a088647h4c_rows_sound (b := (10^14)) (P := a088647h4c_P) (M19 := 9699690) (M := 223092870) (hi := 99999999999999) (w := 134474) a088647h4c_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4c_hr a088647h4c_R265 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_c266 : a088647h4c_RowsGood (10^14) a088647h4c_P 9699690 99999999999999 a088647h4c_xs (a088647h4c_R266.map Prod.fst) :=
  a088647h4c_rows_sound (b := (10^14)) (P := a088647h4c_P) (M19 := 9699690) (M := 223092870) (hi := 99999999999999) (w := 134474) a088647h4c_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4c_hr a088647h4c_R266 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_c267 : a088647h4c_RowsGood (10^14) a088647h4c_P 9699690 99999999999999 a088647h4c_xs (a088647h4c_R267.map Prod.fst) :=
  a088647h4c_rows_sound (b := (10^14)) (P := a088647h4c_P) (M19 := 9699690) (M := 223092870) (hi := 99999999999999) (w := 134474) a088647h4c_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4c_hr a088647h4c_R267 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_c268 : a088647h4c_RowsGood (10^14) a088647h4c_P 9699690 99999999999999 a088647h4c_xs (a088647h4c_R268.map Prod.fst) :=
  a088647h4c_rows_sound (b := (10^14)) (P := a088647h4c_P) (M19 := 9699690) (M := 223092870) (hi := 99999999999999) (w := 134474) a088647h4c_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4c_hr a088647h4c_R268 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_c269 : a088647h4c_RowsGood (10^14) a088647h4c_P 9699690 99999999999999 a088647h4c_xs (a088647h4c_R269.map Prod.fst) :=
  a088647h4c_rows_sound (b := (10^14)) (P := a088647h4c_P) (M19 := 9699690) (M := 223092870) (hi := 99999999999999) (w := 134474) a088647h4c_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4c_hr a088647h4c_R269 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_c270 : a088647h4c_RowsGood (10^14) a088647h4c_P 9699690 99999999999999 a088647h4c_xs (a088647h4c_R270.map Prod.fst) :=
  a088647h4c_rows_sound (b := (10^14)) (P := a088647h4c_P) (M19 := 9699690) (M := 223092870) (hi := 99999999999999) (w := 134474) a088647h4c_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4c_hr a088647h4c_R270 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_c271 : a088647h4c_RowsGood (10^14) a088647h4c_P 9699690 99999999999999 a088647h4c_xs (a088647h4c_R271.map Prod.fst) :=
  a088647h4c_rows_sound (b := (10^14)) (P := a088647h4c_P) (M19 := 9699690) (M := 223092870) (hi := 99999999999999) (w := 134474) a088647h4c_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4c_hr a088647h4c_R271 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_c272 : a088647h4c_RowsGood (10^14) a088647h4c_P 9699690 99999999999999 a088647h4c_xs (a088647h4c_R272.map Prod.fst) :=
  a088647h4c_rows_sound (b := (10^14)) (P := a088647h4c_P) (M19 := 9699690) (M := 223092870) (hi := 99999999999999) (w := 134474) a088647h4c_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4c_hr a088647h4c_R272 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_c273 : a088647h4c_RowsGood (10^14) a088647h4c_P 9699690 99999999999999 a088647h4c_xs (a088647h4c_R273.map Prod.fst) :=
  a088647h4c_rows_sound (b := (10^14)) (P := a088647h4c_P) (M19 := 9699690) (M := 223092870) (hi := 99999999999999) (w := 134474) a088647h4c_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4c_hr a088647h4c_R273 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_c274 : a088647h4c_RowsGood (10^14) a088647h4c_P 9699690 99999999999999 a088647h4c_xs (a088647h4c_R274.map Prod.fst) :=
  a088647h4c_rows_sound (b := (10^14)) (P := a088647h4c_P) (M19 := 9699690) (M := 223092870) (hi := 99999999999999) (w := 134474) a088647h4c_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4c_hr a088647h4c_R274 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_c275 : a088647h4c_RowsGood (10^14) a088647h4c_P 9699690 99999999999999 a088647h4c_xs (a088647h4c_R275.map Prod.fst) :=
  a088647h4c_rows_sound (b := (10^14)) (P := a088647h4c_P) (M19 := 9699690) (M := 223092870) (hi := 99999999999999) (w := 134474) a088647h4c_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4c_hr a088647h4c_R275 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_c276 : a088647h4c_RowsGood (10^14) a088647h4c_P 9699690 99999999999999 a088647h4c_xs (a088647h4c_R276.map Prod.fst) :=
  a088647h4c_rows_sound (b := (10^14)) (P := a088647h4c_P) (M19 := 9699690) (M := 223092870) (hi := 99999999999999) (w := 134474) a088647h4c_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4c_hr a088647h4c_R276 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_c277 : a088647h4c_RowsGood (10^14) a088647h4c_P 9699690 99999999999999 a088647h4c_xs (a088647h4c_R277.map Prod.fst) :=
  a088647h4c_rows_sound (b := (10^14)) (P := a088647h4c_P) (M19 := 9699690) (M := 223092870) (hi := 99999999999999) (w := 134474) a088647h4c_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4c_hr a088647h4c_R277 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_c278 : a088647h4c_RowsGood (10^14) a088647h4c_P 9699690 99999999999999 a088647h4c_xs (a088647h4c_R278.map Prod.fst) :=
  a088647h4c_rows_sound (b := (10^14)) (P := a088647h4c_P) (M19 := 9699690) (M := 223092870) (hi := 99999999999999) (w := 134474) a088647h4c_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4c_hr a088647h4c_R278 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_c279 : a088647h4c_RowsGood (10^14) a088647h4c_P 9699690 99999999999999 a088647h4c_xs (a088647h4c_R279.map Prod.fst) :=
  a088647h4c_rows_sound (b := (10^14)) (P := a088647h4c_P) (M19 := 9699690) (M := 223092870) (hi := 99999999999999) (w := 134474) a088647h4c_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4c_hr a088647h4c_R279 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_c280 : a088647h4c_RowsGood (10^14) a088647h4c_P 9699690 99999999999999 a088647h4c_xs (a088647h4c_R280.map Prod.fst) :=
  a088647h4c_rows_sound (b := (10^14)) (P := a088647h4c_P) (M19 := 9699690) (M := 223092870) (hi := 99999999999999) (w := 134474) a088647h4c_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4c_hr a088647h4c_R280 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_c281 : a088647h4c_RowsGood (10^14) a088647h4c_P 9699690 99999999999999 a088647h4c_xs (a088647h4c_R281.map Prod.fst) :=
  a088647h4c_rows_sound (b := (10^14)) (P := a088647h4c_P) (M19 := 9699690) (M := 223092870) (hi := 99999999999999) (w := 134474) a088647h4c_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4c_hr a088647h4c_R281 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_c282 : a088647h4c_RowsGood (10^14) a088647h4c_P 9699690 99999999999999 a088647h4c_xs (a088647h4c_R282.map Prod.fst) :=
  a088647h4c_rows_sound (b := (10^14)) (P := a088647h4c_P) (M19 := 9699690) (M := 223092870) (hi := 99999999999999) (w := 134474) a088647h4c_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4c_hr a088647h4c_R282 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_c283 : a088647h4c_RowsGood (10^14) a088647h4c_P 9699690 99999999999999 a088647h4c_xs (a088647h4c_R283.map Prod.fst) :=
  a088647h4c_rows_sound (b := (10^14)) (P := a088647h4c_P) (M19 := 9699690) (M := 223092870) (hi := 99999999999999) (w := 134474) a088647h4c_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4c_hr a088647h4c_R283 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_c284 : a088647h4c_RowsGood (10^14) a088647h4c_P 9699690 99999999999999 a088647h4c_xs (a088647h4c_R284.map Prod.fst) :=
  a088647h4c_rows_sound (b := (10^14)) (P := a088647h4c_P) (M19 := 9699690) (M := 223092870) (hi := 99999999999999) (w := 134474) a088647h4c_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4c_hr a088647h4c_R284 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_c285 : a088647h4c_RowsGood (10^14) a088647h4c_P 9699690 99999999999999 a088647h4c_xs (a088647h4c_R285.map Prod.fst) :=
  a088647h4c_rows_sound (b := (10^14)) (P := a088647h4c_P) (M19 := 9699690) (M := 223092870) (hi := 99999999999999) (w := 134474) a088647h4c_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4c_hr a088647h4c_R285 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_c286 : a088647h4c_RowsGood (10^14) a088647h4c_P 9699690 99999999999999 a088647h4c_xs (a088647h4c_R286.map Prod.fst) :=
  a088647h4c_rows_sound (b := (10^14)) (P := a088647h4c_P) (M19 := 9699690) (M := 223092870) (hi := 99999999999999) (w := 134474) a088647h4c_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4c_hr a088647h4c_R286 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4c_c287 : a088647h4c_RowsGood (10^14) a088647h4c_P 9699690 99999999999999 a088647h4c_xs (a088647h4c_R287.map Prod.fst) :=
  a088647h4c_rows_sound (b := (10^14)) (P := a088647h4c_P) (M19 := 9699690) (M := 223092870) (hi := 99999999999999) (w := 134474) a088647h4c_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4c_hr a088647h4c_R287 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem a088647h4c_rows : a088647h4c_RowsGood (10^14) a088647h4c_P 9699690 99999999999999 a088647h4c_xs (a088647h4c_R0.map Prod.fst ++ (a088647h4c_R1.map Prod.fst ++ (a088647h4c_R2.map Prod.fst ++ (a088647h4c_R3.map Prod.fst ++ (a088647h4c_R4.map Prod.fst ++ (a088647h4c_R5.map Prod.fst ++ (a088647h4c_R6.map Prod.fst ++ (a088647h4c_R7.map Prod.fst ++ (a088647h4c_R8.map Prod.fst ++ (a088647h4c_R9.map Prod.fst ++ (a088647h4c_R10.map Prod.fst ++ (a088647h4c_R11.map Prod.fst ++ (a088647h4c_R12.map Prod.fst ++ (a088647h4c_R13.map Prod.fst ++ (a088647h4c_R14.map Prod.fst ++ (a088647h4c_R15.map Prod.fst ++ (a088647h4c_R16.map Prod.fst ++ (a088647h4c_R17.map Prod.fst ++ (a088647h4c_R18.map Prod.fst ++ (a088647h4c_R19.map Prod.fst ++ (a088647h4c_R20.map Prod.fst ++ (a088647h4c_R21.map Prod.fst ++ (a088647h4c_R22.map Prod.fst ++ (a088647h4c_R23.map Prod.fst ++ (a088647h4c_R24.map Prod.fst ++ (a088647h4c_R25.map Prod.fst ++ (a088647h4c_R26.map Prod.fst ++ (a088647h4c_R27.map Prod.fst ++ (a088647h4c_R28.map Prod.fst ++ (a088647h4c_R29.map Prod.fst ++ (a088647h4c_R30.map Prod.fst ++ (a088647h4c_R31.map Prod.fst ++ (a088647h4c_R32.map Prod.fst ++ (a088647h4c_R33.map Prod.fst ++ (a088647h4c_R34.map Prod.fst ++ (a088647h4c_R35.map Prod.fst ++ (a088647h4c_R36.map Prod.fst ++ (a088647h4c_R37.map Prod.fst ++ (a088647h4c_R38.map Prod.fst ++ (a088647h4c_R39.map Prod.fst ++ (a088647h4c_R40.map Prod.fst ++ (a088647h4c_R41.map Prod.fst ++ (a088647h4c_R42.map Prod.fst ++ (a088647h4c_R43.map Prod.fst ++ (a088647h4c_R44.map Prod.fst ++ (a088647h4c_R45.map Prod.fst ++ (a088647h4c_R46.map Prod.fst ++ (a088647h4c_R47.map Prod.fst ++ (a088647h4c_R48.map Prod.fst ++ (a088647h4c_R49.map Prod.fst ++ (a088647h4c_R50.map Prod.fst ++ (a088647h4c_R51.map Prod.fst ++ (a088647h4c_R52.map Prod.fst ++ (a088647h4c_R53.map Prod.fst ++ (a088647h4c_R54.map Prod.fst ++ (a088647h4c_R55.map Prod.fst ++ (a088647h4c_R56.map Prod.fst ++ (a088647h4c_R57.map Prod.fst ++ (a088647h4c_R58.map Prod.fst ++ (a088647h4c_R59.map Prod.fst ++ (a088647h4c_R60.map Prod.fst ++ (a088647h4c_R61.map Prod.fst ++ (a088647h4c_R62.map Prod.fst ++ (a088647h4c_R63.map Prod.fst ++ (a088647h4c_R64.map Prod.fst ++ (a088647h4c_R65.map Prod.fst ++ (a088647h4c_R66.map Prod.fst ++ (a088647h4c_R67.map Prod.fst ++ (a088647h4c_R68.map Prod.fst ++ (a088647h4c_R69.map Prod.fst ++ (a088647h4c_R70.map Prod.fst ++ (a088647h4c_R71.map Prod.fst ++ (a088647h4c_R72.map Prod.fst ++ (a088647h4c_R73.map Prod.fst ++ (a088647h4c_R74.map Prod.fst ++ (a088647h4c_R75.map Prod.fst ++ (a088647h4c_R76.map Prod.fst ++ (a088647h4c_R77.map Prod.fst ++ (a088647h4c_R78.map Prod.fst ++ (a088647h4c_R79.map Prod.fst ++ (a088647h4c_R80.map Prod.fst ++ (a088647h4c_R81.map Prod.fst ++ (a088647h4c_R82.map Prod.fst ++ (a088647h4c_R83.map Prod.fst ++ (a088647h4c_R84.map Prod.fst ++ (a088647h4c_R85.map Prod.fst ++ (a088647h4c_R86.map Prod.fst ++ (a088647h4c_R87.map Prod.fst ++ (a088647h4c_R88.map Prod.fst ++ (a088647h4c_R89.map Prod.fst ++ (a088647h4c_R90.map Prod.fst ++ (a088647h4c_R91.map Prod.fst ++ (a088647h4c_R92.map Prod.fst ++ (a088647h4c_R93.map Prod.fst ++ (a088647h4c_R94.map Prod.fst ++ (a088647h4c_R95.map Prod.fst ++ (a088647h4c_R96.map Prod.fst ++ (a088647h4c_R97.map Prod.fst ++ (a088647h4c_R98.map Prod.fst ++ (a088647h4c_R99.map Prod.fst ++ (a088647h4c_R100.map Prod.fst ++ (a088647h4c_R101.map Prod.fst ++ (a088647h4c_R102.map Prod.fst ++ (a088647h4c_R103.map Prod.fst ++ (a088647h4c_R104.map Prod.fst ++ (a088647h4c_R105.map Prod.fst ++ (a088647h4c_R106.map Prod.fst ++ (a088647h4c_R107.map Prod.fst ++ (a088647h4c_R108.map Prod.fst ++ (a088647h4c_R109.map Prod.fst ++ (a088647h4c_R110.map Prod.fst ++ (a088647h4c_R111.map Prod.fst ++ (a088647h4c_R112.map Prod.fst ++ (a088647h4c_R113.map Prod.fst ++ (a088647h4c_R114.map Prod.fst ++ (a088647h4c_R115.map Prod.fst ++ (a088647h4c_R116.map Prod.fst ++ (a088647h4c_R117.map Prod.fst ++ (a088647h4c_R118.map Prod.fst ++ (a088647h4c_R119.map Prod.fst ++ (a088647h4c_R120.map Prod.fst ++ (a088647h4c_R121.map Prod.fst ++ (a088647h4c_R122.map Prod.fst ++ (a088647h4c_R123.map Prod.fst ++ (a088647h4c_R124.map Prod.fst ++ (a088647h4c_R125.map Prod.fst ++ (a088647h4c_R126.map Prod.fst ++ (a088647h4c_R127.map Prod.fst ++ (a088647h4c_R128.map Prod.fst ++ (a088647h4c_R129.map Prod.fst ++ (a088647h4c_R130.map Prod.fst ++ (a088647h4c_R131.map Prod.fst ++ (a088647h4c_R132.map Prod.fst ++ (a088647h4c_R133.map Prod.fst ++ (a088647h4c_R134.map Prod.fst ++ (a088647h4c_R135.map Prod.fst ++ (a088647h4c_R136.map Prod.fst ++ (a088647h4c_R137.map Prod.fst ++ (a088647h4c_R138.map Prod.fst ++ (a088647h4c_R139.map Prod.fst ++ (a088647h4c_R140.map Prod.fst ++ (a088647h4c_R141.map Prod.fst ++ (a088647h4c_R142.map Prod.fst ++ (a088647h4c_R143.map Prod.fst ++ (a088647h4c_R144.map Prod.fst ++ (a088647h4c_R145.map Prod.fst ++ (a088647h4c_R146.map Prod.fst ++ (a088647h4c_R147.map Prod.fst ++ (a088647h4c_R148.map Prod.fst ++ (a088647h4c_R149.map Prod.fst ++ (a088647h4c_R150.map Prod.fst ++ (a088647h4c_R151.map Prod.fst ++ (a088647h4c_R152.map Prod.fst ++ (a088647h4c_R153.map Prod.fst ++ (a088647h4c_R154.map Prod.fst ++ (a088647h4c_R155.map Prod.fst ++ (a088647h4c_R156.map Prod.fst ++ (a088647h4c_R157.map Prod.fst ++ (a088647h4c_R158.map Prod.fst ++ (a088647h4c_R159.map Prod.fst ++ (a088647h4c_R160.map Prod.fst ++ (a088647h4c_R161.map Prod.fst ++ (a088647h4c_R162.map Prod.fst ++ (a088647h4c_R163.map Prod.fst ++ (a088647h4c_R164.map Prod.fst ++ (a088647h4c_R165.map Prod.fst ++ (a088647h4c_R166.map Prod.fst ++ (a088647h4c_R167.map Prod.fst ++ (a088647h4c_R168.map Prod.fst ++ (a088647h4c_R169.map Prod.fst ++ (a088647h4c_R170.map Prod.fst ++ (a088647h4c_R171.map Prod.fst ++ (a088647h4c_R172.map Prod.fst ++ (a088647h4c_R173.map Prod.fst ++ (a088647h4c_R174.map Prod.fst ++ (a088647h4c_R175.map Prod.fst ++ (a088647h4c_R176.map Prod.fst ++ (a088647h4c_R177.map Prod.fst ++ (a088647h4c_R178.map Prod.fst ++ (a088647h4c_R179.map Prod.fst ++ (a088647h4c_R180.map Prod.fst ++ (a088647h4c_R181.map Prod.fst ++ (a088647h4c_R182.map Prod.fst ++ (a088647h4c_R183.map Prod.fst ++ (a088647h4c_R184.map Prod.fst ++ (a088647h4c_R185.map Prod.fst ++ (a088647h4c_R186.map Prod.fst ++ (a088647h4c_R187.map Prod.fst ++ (a088647h4c_R188.map Prod.fst ++ (a088647h4c_R189.map Prod.fst ++ (a088647h4c_R190.map Prod.fst ++ (a088647h4c_R191.map Prod.fst ++ (a088647h4c_R192.map Prod.fst ++ (a088647h4c_R193.map Prod.fst ++ (a088647h4c_R194.map Prod.fst ++ (a088647h4c_R195.map Prod.fst ++ (a088647h4c_R196.map Prod.fst ++ (a088647h4c_R197.map Prod.fst ++ (a088647h4c_R198.map Prod.fst ++ (a088647h4c_R199.map Prod.fst ++ (a088647h4c_R200.map Prod.fst ++ (a088647h4c_R201.map Prod.fst ++ (a088647h4c_R202.map Prod.fst ++ (a088647h4c_R203.map Prod.fst ++ (a088647h4c_R204.map Prod.fst ++ (a088647h4c_R205.map Prod.fst ++ (a088647h4c_R206.map Prod.fst ++ (a088647h4c_R207.map Prod.fst ++ (a088647h4c_R208.map Prod.fst ++ (a088647h4c_R209.map Prod.fst ++ (a088647h4c_R210.map Prod.fst ++ (a088647h4c_R211.map Prod.fst ++ (a088647h4c_R212.map Prod.fst ++ (a088647h4c_R213.map Prod.fst ++ (a088647h4c_R214.map Prod.fst ++ (a088647h4c_R215.map Prod.fst ++ (a088647h4c_R216.map Prod.fst ++ (a088647h4c_R217.map Prod.fst ++ (a088647h4c_R218.map Prod.fst ++ (a088647h4c_R219.map Prod.fst ++ (a088647h4c_R220.map Prod.fst ++ (a088647h4c_R221.map Prod.fst ++ (a088647h4c_R222.map Prod.fst ++ (a088647h4c_R223.map Prod.fst ++ (a088647h4c_R224.map Prod.fst ++ (a088647h4c_R225.map Prod.fst ++ (a088647h4c_R226.map Prod.fst ++ (a088647h4c_R227.map Prod.fst ++ (a088647h4c_R228.map Prod.fst ++ (a088647h4c_R229.map Prod.fst ++ (a088647h4c_R230.map Prod.fst ++ (a088647h4c_R231.map Prod.fst ++ (a088647h4c_R232.map Prod.fst ++ (a088647h4c_R233.map Prod.fst ++ (a088647h4c_R234.map Prod.fst ++ (a088647h4c_R235.map Prod.fst ++ (a088647h4c_R236.map Prod.fst ++ (a088647h4c_R237.map Prod.fst ++ (a088647h4c_R238.map Prod.fst ++ (a088647h4c_R239.map Prod.fst ++ (a088647h4c_R240.map Prod.fst ++ (a088647h4c_R241.map Prod.fst ++ (a088647h4c_R242.map Prod.fst ++ (a088647h4c_R243.map Prod.fst ++ (a088647h4c_R244.map Prod.fst ++ (a088647h4c_R245.map Prod.fst ++ (a088647h4c_R246.map Prod.fst ++ (a088647h4c_R247.map Prod.fst ++ (a088647h4c_R248.map Prod.fst ++ (a088647h4c_R249.map Prod.fst ++ (a088647h4c_R250.map Prod.fst ++ (a088647h4c_R251.map Prod.fst ++ (a088647h4c_R252.map Prod.fst ++ (a088647h4c_R253.map Prod.fst ++ (a088647h4c_R254.map Prod.fst ++ (a088647h4c_R255.map Prod.fst ++ (a088647h4c_R256.map Prod.fst ++ (a088647h4c_R257.map Prod.fst ++ (a088647h4c_R258.map Prod.fst ++ (a088647h4c_R259.map Prod.fst ++ (a088647h4c_R260.map Prod.fst ++ (a088647h4c_R261.map Prod.fst ++ (a088647h4c_R262.map Prod.fst ++ (a088647h4c_R263.map Prod.fst ++ (a088647h4c_R264.map Prod.fst ++ (a088647h4c_R265.map Prod.fst ++ (a088647h4c_R266.map Prod.fst ++ (a088647h4c_R267.map Prod.fst ++ (a088647h4c_R268.map Prod.fst ++ (a088647h4c_R269.map Prod.fst ++ (a088647h4c_R270.map Prod.fst ++ (a088647h4c_R271.map Prod.fst ++ (a088647h4c_R272.map Prod.fst ++ (a088647h4c_R273.map Prod.fst ++ (a088647h4c_R274.map Prod.fst ++ (a088647h4c_R275.map Prod.fst ++ (a088647h4c_R276.map Prod.fst ++ (a088647h4c_R277.map Prod.fst ++ (a088647h4c_R278.map Prod.fst ++ (a088647h4c_R279.map Prod.fst ++ (a088647h4c_R280.map Prod.fst ++ (a088647h4c_R281.map Prod.fst ++ (a088647h4c_R282.map Prod.fst ++ (a088647h4c_R283.map Prod.fst ++ (a088647h4c_R284.map Prod.fst ++ (a088647h4c_R285.map Prod.fst ++ (a088647h4c_R286.map Prod.fst ++ (a088647h4c_R287.map Prod.fst)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) :=
  (a088647h4c_rowsGood_append a088647h4c_c0 (a088647h4c_rowsGood_append a088647h4c_c1 (a088647h4c_rowsGood_append a088647h4c_c2 (a088647h4c_rowsGood_append a088647h4c_c3 (a088647h4c_rowsGood_append a088647h4c_c4 (a088647h4c_rowsGood_append a088647h4c_c5 (a088647h4c_rowsGood_append a088647h4c_c6 (a088647h4c_rowsGood_append a088647h4c_c7 (a088647h4c_rowsGood_append a088647h4c_c8 (a088647h4c_rowsGood_append a088647h4c_c9 (a088647h4c_rowsGood_append a088647h4c_c10 (a088647h4c_rowsGood_append a088647h4c_c11 (a088647h4c_rowsGood_append a088647h4c_c12 (a088647h4c_rowsGood_append a088647h4c_c13 (a088647h4c_rowsGood_append a088647h4c_c14 (a088647h4c_rowsGood_append a088647h4c_c15 (a088647h4c_rowsGood_append a088647h4c_c16 (a088647h4c_rowsGood_append a088647h4c_c17 (a088647h4c_rowsGood_append a088647h4c_c18 (a088647h4c_rowsGood_append a088647h4c_c19 (a088647h4c_rowsGood_append a088647h4c_c20 (a088647h4c_rowsGood_append a088647h4c_c21 (a088647h4c_rowsGood_append a088647h4c_c22 (a088647h4c_rowsGood_append a088647h4c_c23 (a088647h4c_rowsGood_append a088647h4c_c24 (a088647h4c_rowsGood_append a088647h4c_c25 (a088647h4c_rowsGood_append a088647h4c_c26 (a088647h4c_rowsGood_append a088647h4c_c27 (a088647h4c_rowsGood_append a088647h4c_c28 (a088647h4c_rowsGood_append a088647h4c_c29 (a088647h4c_rowsGood_append a088647h4c_c30 (a088647h4c_rowsGood_append a088647h4c_c31 (a088647h4c_rowsGood_append a088647h4c_c32 (a088647h4c_rowsGood_append a088647h4c_c33 (a088647h4c_rowsGood_append a088647h4c_c34 (a088647h4c_rowsGood_append a088647h4c_c35 (a088647h4c_rowsGood_append a088647h4c_c36 (a088647h4c_rowsGood_append a088647h4c_c37 (a088647h4c_rowsGood_append a088647h4c_c38 (a088647h4c_rowsGood_append a088647h4c_c39 (a088647h4c_rowsGood_append a088647h4c_c40 (a088647h4c_rowsGood_append a088647h4c_c41 (a088647h4c_rowsGood_append a088647h4c_c42 (a088647h4c_rowsGood_append a088647h4c_c43 (a088647h4c_rowsGood_append a088647h4c_c44 (a088647h4c_rowsGood_append a088647h4c_c45 (a088647h4c_rowsGood_append a088647h4c_c46 (a088647h4c_rowsGood_append a088647h4c_c47 (a088647h4c_rowsGood_append a088647h4c_c48 (a088647h4c_rowsGood_append a088647h4c_c49 (a088647h4c_rowsGood_append a088647h4c_c50 (a088647h4c_rowsGood_append a088647h4c_c51 (a088647h4c_rowsGood_append a088647h4c_c52 (a088647h4c_rowsGood_append a088647h4c_c53 (a088647h4c_rowsGood_append a088647h4c_c54 (a088647h4c_rowsGood_append a088647h4c_c55 (a088647h4c_rowsGood_append a088647h4c_c56 (a088647h4c_rowsGood_append a088647h4c_c57 (a088647h4c_rowsGood_append a088647h4c_c58 (a088647h4c_rowsGood_append a088647h4c_c59 (a088647h4c_rowsGood_append a088647h4c_c60 (a088647h4c_rowsGood_append a088647h4c_c61 (a088647h4c_rowsGood_append a088647h4c_c62 (a088647h4c_rowsGood_append a088647h4c_c63 (a088647h4c_rowsGood_append a088647h4c_c64 (a088647h4c_rowsGood_append a088647h4c_c65 (a088647h4c_rowsGood_append a088647h4c_c66 (a088647h4c_rowsGood_append a088647h4c_c67 (a088647h4c_rowsGood_append a088647h4c_c68 (a088647h4c_rowsGood_append a088647h4c_c69 (a088647h4c_rowsGood_append a088647h4c_c70 (a088647h4c_rowsGood_append a088647h4c_c71 (a088647h4c_rowsGood_append a088647h4c_c72 (a088647h4c_rowsGood_append a088647h4c_c73 (a088647h4c_rowsGood_append a088647h4c_c74 (a088647h4c_rowsGood_append a088647h4c_c75 (a088647h4c_rowsGood_append a088647h4c_c76 (a088647h4c_rowsGood_append a088647h4c_c77 (a088647h4c_rowsGood_append a088647h4c_c78 (a088647h4c_rowsGood_append a088647h4c_c79 (a088647h4c_rowsGood_append a088647h4c_c80 (a088647h4c_rowsGood_append a088647h4c_c81 (a088647h4c_rowsGood_append a088647h4c_c82 (a088647h4c_rowsGood_append a088647h4c_c83 (a088647h4c_rowsGood_append a088647h4c_c84 (a088647h4c_rowsGood_append a088647h4c_c85 (a088647h4c_rowsGood_append a088647h4c_c86 (a088647h4c_rowsGood_append a088647h4c_c87 (a088647h4c_rowsGood_append a088647h4c_c88 (a088647h4c_rowsGood_append a088647h4c_c89 (a088647h4c_rowsGood_append a088647h4c_c90 (a088647h4c_rowsGood_append a088647h4c_c91 (a088647h4c_rowsGood_append a088647h4c_c92 (a088647h4c_rowsGood_append a088647h4c_c93 (a088647h4c_rowsGood_append a088647h4c_c94 (a088647h4c_rowsGood_append a088647h4c_c95 (a088647h4c_rowsGood_append a088647h4c_c96 (a088647h4c_rowsGood_append a088647h4c_c97 (a088647h4c_rowsGood_append a088647h4c_c98 (a088647h4c_rowsGood_append a088647h4c_c99 (a088647h4c_rowsGood_append a088647h4c_c100 (a088647h4c_rowsGood_append a088647h4c_c101 (a088647h4c_rowsGood_append a088647h4c_c102 (a088647h4c_rowsGood_append a088647h4c_c103 (a088647h4c_rowsGood_append a088647h4c_c104 (a088647h4c_rowsGood_append a088647h4c_c105 (a088647h4c_rowsGood_append a088647h4c_c106 (a088647h4c_rowsGood_append a088647h4c_c107 (a088647h4c_rowsGood_append a088647h4c_c108 (a088647h4c_rowsGood_append a088647h4c_c109 (a088647h4c_rowsGood_append a088647h4c_c110 (a088647h4c_rowsGood_append a088647h4c_c111 (a088647h4c_rowsGood_append a088647h4c_c112 (a088647h4c_rowsGood_append a088647h4c_c113 (a088647h4c_rowsGood_append a088647h4c_c114 (a088647h4c_rowsGood_append a088647h4c_c115 (a088647h4c_rowsGood_append a088647h4c_c116 (a088647h4c_rowsGood_append a088647h4c_c117 (a088647h4c_rowsGood_append a088647h4c_c118 (a088647h4c_rowsGood_append a088647h4c_c119 (a088647h4c_rowsGood_append a088647h4c_c120 (a088647h4c_rowsGood_append a088647h4c_c121 (a088647h4c_rowsGood_append a088647h4c_c122 (a088647h4c_rowsGood_append a088647h4c_c123 (a088647h4c_rowsGood_append a088647h4c_c124 (a088647h4c_rowsGood_append a088647h4c_c125 (a088647h4c_rowsGood_append a088647h4c_c126 (a088647h4c_rowsGood_append a088647h4c_c127 (a088647h4c_rowsGood_append a088647h4c_c128 (a088647h4c_rowsGood_append a088647h4c_c129 (a088647h4c_rowsGood_append a088647h4c_c130 (a088647h4c_rowsGood_append a088647h4c_c131 (a088647h4c_rowsGood_append a088647h4c_c132 (a088647h4c_rowsGood_append a088647h4c_c133 (a088647h4c_rowsGood_append a088647h4c_c134 (a088647h4c_rowsGood_append a088647h4c_c135 (a088647h4c_rowsGood_append a088647h4c_c136 (a088647h4c_rowsGood_append a088647h4c_c137 (a088647h4c_rowsGood_append a088647h4c_c138 (a088647h4c_rowsGood_append a088647h4c_c139 (a088647h4c_rowsGood_append a088647h4c_c140 (a088647h4c_rowsGood_append a088647h4c_c141 (a088647h4c_rowsGood_append a088647h4c_c142 (a088647h4c_rowsGood_append a088647h4c_c143 (a088647h4c_rowsGood_append a088647h4c_c144 (a088647h4c_rowsGood_append a088647h4c_c145 (a088647h4c_rowsGood_append a088647h4c_c146 (a088647h4c_rowsGood_append a088647h4c_c147 (a088647h4c_rowsGood_append a088647h4c_c148 (a088647h4c_rowsGood_append a088647h4c_c149 (a088647h4c_rowsGood_append a088647h4c_c150 (a088647h4c_rowsGood_append a088647h4c_c151 (a088647h4c_rowsGood_append a088647h4c_c152 (a088647h4c_rowsGood_append a088647h4c_c153 (a088647h4c_rowsGood_append a088647h4c_c154 (a088647h4c_rowsGood_append a088647h4c_c155 (a088647h4c_rowsGood_append a088647h4c_c156 (a088647h4c_rowsGood_append a088647h4c_c157 (a088647h4c_rowsGood_append a088647h4c_c158 (a088647h4c_rowsGood_append a088647h4c_c159 (a088647h4c_rowsGood_append a088647h4c_c160 (a088647h4c_rowsGood_append a088647h4c_c161 (a088647h4c_rowsGood_append a088647h4c_c162 (a088647h4c_rowsGood_append a088647h4c_c163 (a088647h4c_rowsGood_append a088647h4c_c164 (a088647h4c_rowsGood_append a088647h4c_c165 (a088647h4c_rowsGood_append a088647h4c_c166 (a088647h4c_rowsGood_append a088647h4c_c167 (a088647h4c_rowsGood_append a088647h4c_c168 (a088647h4c_rowsGood_append a088647h4c_c169 (a088647h4c_rowsGood_append a088647h4c_c170 (a088647h4c_rowsGood_append a088647h4c_c171 (a088647h4c_rowsGood_append a088647h4c_c172 (a088647h4c_rowsGood_append a088647h4c_c173 (a088647h4c_rowsGood_append a088647h4c_c174 (a088647h4c_rowsGood_append a088647h4c_c175 (a088647h4c_rowsGood_append a088647h4c_c176 (a088647h4c_rowsGood_append a088647h4c_c177 (a088647h4c_rowsGood_append a088647h4c_c178 (a088647h4c_rowsGood_append a088647h4c_c179 (a088647h4c_rowsGood_append a088647h4c_c180 (a088647h4c_rowsGood_append a088647h4c_c181 (a088647h4c_rowsGood_append a088647h4c_c182 (a088647h4c_rowsGood_append a088647h4c_c183 (a088647h4c_rowsGood_append a088647h4c_c184 (a088647h4c_rowsGood_append a088647h4c_c185 (a088647h4c_rowsGood_append a088647h4c_c186 (a088647h4c_rowsGood_append a088647h4c_c187 (a088647h4c_rowsGood_append a088647h4c_c188 (a088647h4c_rowsGood_append a088647h4c_c189 (a088647h4c_rowsGood_append a088647h4c_c190 (a088647h4c_rowsGood_append a088647h4c_c191 (a088647h4c_rowsGood_append a088647h4c_c192 (a088647h4c_rowsGood_append a088647h4c_c193 (a088647h4c_rowsGood_append a088647h4c_c194 (a088647h4c_rowsGood_append a088647h4c_c195 (a088647h4c_rowsGood_append a088647h4c_c196 (a088647h4c_rowsGood_append a088647h4c_c197 (a088647h4c_rowsGood_append a088647h4c_c198 (a088647h4c_rowsGood_append a088647h4c_c199 (a088647h4c_rowsGood_append a088647h4c_c200 (a088647h4c_rowsGood_append a088647h4c_c201 (a088647h4c_rowsGood_append a088647h4c_c202 (a088647h4c_rowsGood_append a088647h4c_c203 (a088647h4c_rowsGood_append a088647h4c_c204 (a088647h4c_rowsGood_append a088647h4c_c205 (a088647h4c_rowsGood_append a088647h4c_c206 (a088647h4c_rowsGood_append a088647h4c_c207 (a088647h4c_rowsGood_append a088647h4c_c208 (a088647h4c_rowsGood_append a088647h4c_c209 (a088647h4c_rowsGood_append a088647h4c_c210 (a088647h4c_rowsGood_append a088647h4c_c211 (a088647h4c_rowsGood_append a088647h4c_c212 (a088647h4c_rowsGood_append a088647h4c_c213 (a088647h4c_rowsGood_append a088647h4c_c214 (a088647h4c_rowsGood_append a088647h4c_c215 (a088647h4c_rowsGood_append a088647h4c_c216 (a088647h4c_rowsGood_append a088647h4c_c217 (a088647h4c_rowsGood_append a088647h4c_c218 (a088647h4c_rowsGood_append a088647h4c_c219 (a088647h4c_rowsGood_append a088647h4c_c220 (a088647h4c_rowsGood_append a088647h4c_c221 (a088647h4c_rowsGood_append a088647h4c_c222 (a088647h4c_rowsGood_append a088647h4c_c223 (a088647h4c_rowsGood_append a088647h4c_c224 (a088647h4c_rowsGood_append a088647h4c_c225 (a088647h4c_rowsGood_append a088647h4c_c226 (a088647h4c_rowsGood_append a088647h4c_c227 (a088647h4c_rowsGood_append a088647h4c_c228 (a088647h4c_rowsGood_append a088647h4c_c229 (a088647h4c_rowsGood_append a088647h4c_c230 (a088647h4c_rowsGood_append a088647h4c_c231 (a088647h4c_rowsGood_append a088647h4c_c232 (a088647h4c_rowsGood_append a088647h4c_c233 (a088647h4c_rowsGood_append a088647h4c_c234 (a088647h4c_rowsGood_append a088647h4c_c235 (a088647h4c_rowsGood_append a088647h4c_c236 (a088647h4c_rowsGood_append a088647h4c_c237 (a088647h4c_rowsGood_append a088647h4c_c238 (a088647h4c_rowsGood_append a088647h4c_c239 (a088647h4c_rowsGood_append a088647h4c_c240 (a088647h4c_rowsGood_append a088647h4c_c241 (a088647h4c_rowsGood_append a088647h4c_c242 (a088647h4c_rowsGood_append a088647h4c_c243 (a088647h4c_rowsGood_append a088647h4c_c244 (a088647h4c_rowsGood_append a088647h4c_c245 (a088647h4c_rowsGood_append a088647h4c_c246 (a088647h4c_rowsGood_append a088647h4c_c247 (a088647h4c_rowsGood_append a088647h4c_c248 (a088647h4c_rowsGood_append a088647h4c_c249 (a088647h4c_rowsGood_append a088647h4c_c250 (a088647h4c_rowsGood_append a088647h4c_c251 (a088647h4c_rowsGood_append a088647h4c_c252 (a088647h4c_rowsGood_append a088647h4c_c253 (a088647h4c_rowsGood_append a088647h4c_c254 (a088647h4c_rowsGood_append a088647h4c_c255 (a088647h4c_rowsGood_append a088647h4c_c256 (a088647h4c_rowsGood_append a088647h4c_c257 (a088647h4c_rowsGood_append a088647h4c_c258 (a088647h4c_rowsGood_append a088647h4c_c259 (a088647h4c_rowsGood_append a088647h4c_c260 (a088647h4c_rowsGood_append a088647h4c_c261 (a088647h4c_rowsGood_append a088647h4c_c262 (a088647h4c_rowsGood_append a088647h4c_c263 (a088647h4c_rowsGood_append a088647h4c_c264 (a088647h4c_rowsGood_append a088647h4c_c265 (a088647h4c_rowsGood_append a088647h4c_c266 (a088647h4c_rowsGood_append a088647h4c_c267 (a088647h4c_rowsGood_append a088647h4c_c268 (a088647h4c_rowsGood_append a088647h4c_c269 (a088647h4c_rowsGood_append a088647h4c_c270 (a088647h4c_rowsGood_append a088647h4c_c271 (a088647h4c_rowsGood_append a088647h4c_c272 (a088647h4c_rowsGood_append a088647h4c_c273 (a088647h4c_rowsGood_append a088647h4c_c274 (a088647h4c_rowsGood_append a088647h4c_c275 (a088647h4c_rowsGood_append a088647h4c_c276 (a088647h4c_rowsGood_append a088647h4c_c277 (a088647h4c_rowsGood_append a088647h4c_c278 (a088647h4c_rowsGood_append a088647h4c_c279 (a088647h4c_rowsGood_append a088647h4c_c280 (a088647h4c_rowsGood_append a088647h4c_c281 (a088647h4c_rowsGood_append a088647h4c_c282 (a088647h4c_rowsGood_append a088647h4c_c283 (a088647h4c_rowsGood_append a088647h4c_c284 (a088647h4c_rowsGood_append a088647h4c_c285 (a088647h4c_rowsGood_append a088647h4c_c286 a088647h4c_c287)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem a088647h4c_main (m : ℕ) (hl : 70000000000000 ≤ m) (hh : m ≤ 99999999999999) : a088647h4c_Good (10^14) a088647h4c_P a088647h4c_xs m :=
  a088647h4c_cover_sound (M := 9699690) (ps := [2, 3, 5, 7, 11, 13, 17, 19]) (by norm_num) (by decide +kernel)
    (by simp [a088647h4c_xs]) (by decide +kernel) (by decide +kernel) a088647h4c_rows m hl hh

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem a088647h4c_P_small (p : ℕ) (hp : p.Prime) (hd : p ∣ a088647h4c_P) : p ≤ 100000 :=
  a088647h4c_prod_small a088647h4c_gs (by decide +kernel) p hp hd

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem OMA.solution : OMA.R_oeis_a088647_R1_H4_R1.H3 := by
  intro m hlo hhi
  obtain ⟨x, hx, q, hq1, hq2, hmod⟩ := a088647h4c_main m hlo (by omega)
  have hbase : 1 < (10 : ℕ) := by decide
  have hlen : (Nat.digits 10 m).length = 14 := by
    have h1 := (Nat.lt_digits_length_iff hbase m).2 (show 10^13 ≤ m by norm_num; omega)
    have h2 := (Nat.digits_length_le_iff hbase m).2 (show m < 10^14 by norm_num; omega)
    omega
  refine ⟨x, hx, ?_⟩
  rw [OMA.S_oeis_a088647.concatenate, hlen]
  intro hp
  have hdvd : q ∣ x*10^14+m := Nat.dvd_of_mod_eq_zero hmod
  have hge : m ≤ x*10^14+m := Nat.le_add_left _ _
  rcases hp.eq_one_or_self_of_dvd q hdvd with h | h
  · omega
  · rcases hq2 with hq2 | hq2
    · rw [h] at hq2
      have h2 : 2*(x*10^14+m) ≤ (x*10^14+m)*(x*10^14+m) := Nat.mul_le_mul_right _ (by omega)
      omega
    · have := a088647h4c_P_small _ hp (h ▸ hq2)
      omega
