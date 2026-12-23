import OMAReductions.R_oeis_a088647_R1
namespace A088647Mask
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def rep (q a : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => 2^q * rep q a n + a

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem rep_geom (q a n : ℕ) : (2^q-1)*rep q a n + a = a*2^(q*n) := by
  have hB : 2^q-1+1 = 2^q := Nat.sub_add_cancel (Nat.two_pow_pos q)
  induction n with
  | zero => simp [rep]
  | succ n ih =>
    rw [rep, Nat.mul_succ, pow_add, ← mul_assoc, ← ih]
    nlinarith only [congrArg (fun z : ℕ => z*a) hB]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem rep_scale (q a n : ℕ) : rep q a n = a * rep q 1 n := by
  induction n with
  | zero => simp [rep]
  | succ n ih => rw [rep,rep,ih]; ring

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem rep_eq {q : ℕ} (hq : 0 < q) (a n : ℕ) :
    rep q a n = a * ((2^(q*n)-1)/(2^q-1)) := by
  have h : 0 < 2^q-1 := by
    have := Nat.pow_lt_pow_right (by decide : 1 < 2) hq
    simpa using Nat.sub_pos_of_lt this
  have H := rep_geom q 1 n
  simp only [one_mul] at H
  have K : (2^q-1) * rep q 1 n = 2^(q*n)-1 := by omega
  have hdiv := Nat.eq_div_of_mul_eq_right h.ne' K
  rw [rep_scale,hdiv]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem rep_bit {q a n i : ℕ} (hq : 0 < q) (ha : a < 2^q) (hi : i < q*n) :
    (rep q a n).testBit i = a.testBit (i%q) := by
  induction n generalizing i with
  | zero => simp at hi
  | succ n ih =>
    rw [rep, Nat.testBit_two_pow_mul_add _ ha]
    by_cases hz : i < q
    · simp [hz,Nat.mod_eq_of_lt hz]
    · have hstep : i-q < q*n := by rw [Nat.mul_succ] at hi; omega
      have he : i-q+q=i := by omega
      rw [if_neg hz, ih hstep]
      conv_rhs => rw [← he, Nat.add_mod, Nat.mod_self, add_zero, Nat.mod_mod]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def extend (w q a : ℕ) : ℕ := a * ((2^(q*((w+2*q-2)/q)) - 1) / (2^q-1))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem repeat_bit {w q a i t : ℕ} (hq : 0 < q) (ha : a < 2^q)
    (hi : i < w) (ht : t < q) :
    ((extend w q a) >>> t).testBit i = a.testBit ((t+i)%q) := by
  have hr := Nat.mod_add_div (w+2*q-2) q
  have hb := Nat.mod_lt (w+2*q-2) hq
  have hbound : t+i < q*((w+2*q-2)/q) := by omega
  rw [Nat.testBit_shiftRight,extend,← rep_eq hq,rep_bit hq ha hbound]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem ones_bit (w i : ℕ) : (2^w-1).testBit i = decide (i < w) := by
  have h := Nat.testBit_two_pow_sub_succ (x := 0) (n := w) (by positivity) i
  simpa using h

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def bitMask {α : Type} (ix : α → ℕ) : List α → ℕ
  | [] => 0
  | a::as => 2^(ix a) ||| bitMask ix as

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem bitMask_bit {α : Type} (ix : α → ℕ) (as : List α) (i : ℕ) :
    (bitMask ix as).testBit i = true ↔ ∃ a ∈ as, ix a = i := by
  induction as with
  | nil => simp [bitMask]
  | cons a as ih =>
    simp only [bitMask,Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq,ih]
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
private def gap (b : ℕ) (xs : List ℕ) (m : ℕ) : Prop := ∃ x ∈ xs, ¬ (x*b+m).Prime

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem proper_factor {b m x q : ℕ} {xs : List ℕ} (hx : x ∈ xs)
    (hq : 1 < q) (hqb : q < x*b+m) (hd : (x*b+m)%q = 0) : gap b xs m := by
  refine ⟨x,hx,fun hp => ?_⟩
  rcases hp.eq_one_or_self_of_dvd q (Nat.dvd_of_mod_eq_zero hd) with h|h <;> omega

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def ix (b q inv x : ℕ) : ℕ := (q - (x*b*inv)%q)%q
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def block (b q inv : ℕ) (xs : List ℕ) : ℕ := (2^q-1) ^^^ bitMask (ix b q inv) xs

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem block_lt {q : ℕ} (hq : 0 < q) (b inv : ℕ) (xs : List ℕ) :
    block b q inv xs < 2^q := by
  apply Nat.lt_pow_two_of_testBit
  intro i hi
  have hn : (bitMask (ix b q inv) xs).testBit i ≠ true := by
    intro h
    obtain ⟨x,hx,he⟩ := (bitMask_bit _ _ _).mp h
    have hm := Nat.mod_lt (q-(x*b*inv)%q) hq
    unfold ix at he
    omega
  have hf : (bitMask (ix b q inv) xs).testBit i = false := Bool.eq_false_iff.mpr hn
  simp [block,ones_bit,hf,show ¬ i<q by omega]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem residue_eq {b M first t q inv x : ℕ} (hq : 0 < q)
    (hinv : M*inv%q=1) (hx : ix b q inv x = (first*inv%q+t)%q) :
    (x*b+(first+M*t))%q=0 := by
  have hr : ((x*b+(first+M*t))*inv)%q = ((x*b*inv)%q + (first*inv%q+t)%q)%q := by
    rw [show (x*b+(first+M*t))*inv = x*b*inv+(first*inv+(M*inv)*t) by ring]
    rw [Nat.add_mod (x*b*inv),Nat.add_mod (first*inv),Nat.mul_mod (M*inv), hinv, one_mul]
    simp only [Nat.mod_mod, Nat.add_mod_mod]
  have he : ((x*b*inv)%q + (first*inv%q+t)%q)%q=0 := by
    rw [← hx,ix,Nat.add_mod_mod]
    rw [Nat.add_sub_of_le (Nat.mod_lt _ hq).le,Nat.mod_self]
  have z : (((x*b+(first+M*t))*inv)*M)%q=0 := by rw [Nat.mul_mod,hr,he,zero_mul,Nat.zero_mod]
  rw [show (x*b+(first+M*t))*inv*M=(x*b+(first+M*t))*(M*inv) by ring,Nat.mul_mod,hinv,mul_one,Nat.mod_mod] at z
  exact z

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem sieve_sound {b M lo first t w q inv : ℕ} {xs : List ℕ}
    (hxs : ∀ x ∈ xs, 0 < x) (hfirst : lo ≤ first) (hq : 1 < q) (hmax : q < b+lo)
    (hinv : M*inv%q=1) (ht : t < w)
    (hb : ((extend w q (block b q inv xs)) >>> (first*inv%q)).testBit t = false) :
    gap b xs (first+M*t) := by
  rw [repeat_bit hq.pos (block_lt hq.pos b inv xs) ht (Nat.mod_lt _ hq.pos)] at hb
  have hi := Nat.mod_lt (first*inv%q+t) hq.pos
  rw [block,Nat.testBit_xor,ones_bit,decide_eq_true hi] at hb
  have hbit : (bitMask (ix b q inv) xs).testBit ((first*inv%q+t)%q) = true := by
    cases h : (bitMask (ix b q inv) xs).testBit ((first*inv%q+t)%q) <;> simp_all
  obtain ⟨x,hx,he⟩ := (bitMask_bit _ _ _).mp hbit
  have hle : b ≤ x*b := by simpa using Nat.mul_le_mul_right b (hxs x hx)
  exact proper_factor hx hq (by omega) (residue_eq hq.pos hinv he)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def ruleOK (b M lo : ℕ) (r : ℕ × ℕ) : Bool :=
  decide (1 < r.1 ∧ r.1 < b+lo ∧ M*r.2%r.1=1)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def masks (b w : ℕ) (xs : List ℕ) (rs : List (ℕ × ℕ)) : List (ℕ × ℕ × ℕ) :=
  rs.map fun (q,inv) => (q,inv,extend w q (block b q inv xs))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def maskStep (first v : ℕ) (rule : ℕ × ℕ × ℕ) : ℕ :=
  if v=0 then 0 else v &&& (rule.2.2 >>> (first*rule.2.1%rule.1))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem fold_sound {b M lo first t w : ℕ} {xs : List ℕ}
    (hxs : ∀ x ∈ xs, 0 < x) (hfirst : lo ≤ first) (ht : t < w)
    {rs : List (ℕ × ℕ)} (hr : rs.all (ruleOK b M lo) = true)
    {v : ℕ} (hstart : v.testBit t = true)
    (hz : ((masks b w xs rs).foldl (maskStep first) v).testBit t = false) :
    gap b xs (first+M*t) := by
  induction rs generalizing v with
  | nil => simp [masks,hstart] at hz
  | cons r rs ih =>
    obtain ⟨q,inv⟩ := r
    simp only [List.all_cons,Bool.and_eq_true,ruleOK,decide_eq_true_eq] at hr
    obtain ⟨⟨hq,hmax,hinv⟩,hrest⟩ := hr
    have hv : v ≠ 0 := by intro h; simp [h] at hstart
    cases hbit : ((extend w q (block b q inv xs)) >>> (first*inv%q)).testBit t with
    | false => exact sieve_sound hxs hfirst hq hmax hinv ht hbit
    | true =>
      apply ih hrest (v := v &&& (extend w q (block b q inv xs) >>> (first*inv%q)))
      · simpa only [Nat.testBit_and,hstart,hbit,Bool.true_and]
      · simpa only [masks,List.map_cons,List.foldl_cons,maskStep,if_neg hv] using hz

private abbrev Witness := ℕ × ℕ × ℕ
private structure Row where
  first : ℕ
  width : ℕ
  count : ℕ
  digits : ℕ

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def unpack : ℕ → ℕ → List Witness
  | 0, _ => []
  | n+1, z => (z%131072,z/131072%16,z/2097152%137438953472) :: unpack n (z/288230376151711744)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def factorOK (b M first : ℕ) (xs : List ℕ) (r : Witness) : Bool :=
  match xs[r.2.1]? with
  | none => false
  | some x => decide (1 < r.2.2 ∧ r.2.2 < x*b+(first+M*r.1) ∧ (x*b+(first+M*r.1))%r.2.2=0)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem factorOK_sound {b M first : ℕ} {xs : List ℕ} {r : Witness}
    (h : factorOK b M first xs r = true) : gap b xs (first+M*r.1) := by
  unfold factorOK at h
  cases e : xs[r.2.1]? with
  | none => simp [e] at h
  | some x =>
    simp only [e,decide_eq_true_eq] at h
    exact proper_factor (List.mem_of_getElem? e) h.1 h.2.1 h.2.2

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def rowOK (b M w lo hi : ℕ) (xs : List ℕ) (rs : List (ℕ × ℕ × ℕ)) (r : Row) : Bool :=
  let ws := unpack r.count r.digits
  decide (lo ≤ r.first ∧ r.first < lo+M ∧ r.width ≤ w ∧ hi < r.first+M*r.width) &&
    (ws.all (factorOK b M r.first xs) &&
     (rs.foldl (maskStep r.first) (2^r.width-1) == bitMask Prod.fst ws))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem rowOK_sound {b M w lo hi : ℕ} {xs : List ℕ} {rs : List (ℕ × ℕ)} {r : Row}
    (hxs : ∀ x ∈ xs, 0 < x) (hr : rs.all (ruleOK b M lo)=true)
    (hok : rowOK b M w lo hi xs (masks b w xs rs) r=true) :
    (lo ≤ r.first ∧ r.first < lo+M ∧ hi < r.first+M*r.width) ∧
      ∀ t < r.width, gap b xs (r.first+M*t) := by
  simp only [rowOK,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at hok
  obtain ⟨⟨hl,hm,hw,hh⟩,hfac,heq⟩ := hok
  refine ⟨⟨hl,hm,hh⟩,?_⟩
  intro t ht
  cases hbit : (bitMask Prod.fst (unpack r.count r.digits)).testBit t with
  | false =>
    apply fold_sound hxs hl (lt_of_lt_of_le ht hw) hr (v := 2^r.width-1)
    · simp [ones_bit,ht]
    · rwa [heq]
  | true =>
    obtain ⟨wr,hrw,he⟩ := (bitMask_bit _ _ _).mp hbit
    simpa only [he] using factorOK_sound ((List.all_eq_true.mp hfac) wr hrw)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def CheckedRows (b M lo hi : ℕ) (xs : List ℕ) (rows : List Row) : Prop :=
  ∀ r ∈ rows, (lo ≤ r.first ∧ r.first < lo+M ∧ hi < r.first+M*r.width) ∧
    ∀ t < r.width, gap b xs (r.first+M*t)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem checkedRows_sound {b M w lo hi : ℕ} {xs : List ℕ} {rs : List (ℕ × ℕ)}
    {rows : List Row} (hxs : ∀ x ∈ xs, 0 < x) (hr : rs.all (ruleOK b M lo)=true)
    (h : rows.all (rowOK b M w lo hi xs (masks b w xs rs)) = true) :
    CheckedRows b M lo hi xs rows :=
  fun r hrw => rowOK_sound hxs hr ((List.all_eq_true.mp h) r hrw)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem checkedRows_append {b M lo hi xs rows rows' : _}
    (h : CheckedRows b M lo hi xs rows) (h' : CheckedRows b M lo hi xs rows') :
    CheckedRows b M lo hi xs (rows++rows') := by
  intro r hr
  rcases List.mem_append.mp hr with hr|hr
  · exact h r hr
  · exact h' r hr
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def extendWheel (b M q : ℕ) (xs acc : List ℕ) : List ℕ :=
  acc.flatMap fun a => ((List.range q).map fun i => a+M*i).filter fun z =>
    xs.all fun x => (x*b+z)%q != 0

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem liftMod (m M q : ℕ) : m%(M*q) = m%M + M*(m/M%q) := by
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
private theorem mod_prod (v M q : ℕ) : v%(M*q)%q=v%q :=
  Nat.mod_mod_of_dvd _ (dvd_mul_left q M)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def wheel : List ℕ → ℕ → List ℕ → ℕ → List ℕ → ℕ × List ℕ
  | [], _, _, M, acc => (M,acc)
  | q::qs,b,xs,M,acc => wheel qs b xs (M*q) (extendWheel b M q xs acc)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem wheel_mem (ps : List ℕ) (b m M : ℕ) (xs acc : List ℕ)
    (hp : ∀ q ∈ ps, 0 < q)
    (hm : ∀ q ∈ ps, ∀ x ∈ xs, (x*b+m)%q ≠ 0)
    (hacc : m%M ∈ acc) : m%(wheel ps b xs M acc).1 ∈ (wheel ps b xs M acc).2 := by
  induction ps generalizing M acc with
  | nil => exact hacc
  | cons q qs ih =>
    have hq : 0 < q := hp q List.mem_cons_self
    apply ih (M*q) (extendWheel b M q xs acc)
    · exact fun a ha => hp a (List.mem_cons_of_mem _ ha)
    · exact fun a ha => hm a (List.mem_cons_of_mem _ ha)
    · refine List.mem_flatMap.mpr ⟨m%M,hacc,List.mem_filter.mpr ⟨?_,?_⟩⟩
      · refine List.mem_map.mpr ⟨m/M%q,List.mem_range.mpr (Nat.mod_lt _ hq),?_⟩
        exact (liftMod m M q).symm
      · apply List.all_eq_true.mpr
        intro x hx
        rw [bne_iff_ne]
        intro hz
        apply hm q List.mem_cons_self x hx
        rw [Nat.add_mod, ← mod_prod m M q, ← Nat.add_mod]
        exact hz

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def firstOf (lo M a : ℕ) := lo+(a+M-lo%M)%M

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem firstOf_congr {lo M m : ℕ} (hM : 0 < M) (hlo : lo ≤ m) :
    firstOf lo M (m%M) = lo+(m-lo)%M := by
  unfold firstOf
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
set_option maxRecDepth 8192 in
private def wheelOK (b lo : ℕ) (ps : List ℕ) : Bool := ps.all fun q => decide (1 < q ∧ q < b+lo)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def cover (b M lo hi : ℕ) (xs ps : List ℕ) : List ℕ :=
  ((wheel ps b xs 1 [0]).2.map (firstOf lo M)).filter (· ≤ hi)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem bin_sound {b M lo hi : ℕ} {xs ps : List ℕ} {rows : List Row}
    (hM : 0 < M) (he : (wheel ps b xs 1 [0]).1 = M)
    (hxs : ∀ x ∈ xs, 0 < x) (hps : wheelOK b lo ps = true)
    (hc : rows.map Row.first = cover b M lo hi xs ps)
    (hs : CheckedRows b M lo hi xs rows) (m : ℕ) (hl : lo ≤ m) (hh : m ≤ hi) : gap b xs m := by
  by_contra hn
  have hp (q : ℕ) (hq : q ∈ ps) : 1 < q ∧ q < b+lo := by
    exact of_decide_eq_true (List.all_eq_true.mp hps q hq)
  have hmod (q : ℕ) (hq : q ∈ ps) (x : ℕ) (hx : x ∈ xs) : (x*b+m)%q ≠ 0 := by
    intro hz
    have hle : b ≤ x*b := by simpa using Nat.mul_le_mul_right b (hxs x hx)
    exact hn (proper_factor hx (hp q hq).1 (by have := (hp q hq).2; omega) hz)
  have hw := wheel_mem ps b m 1 xs [0] (fun q hq => (hp q hq).1.pos) hmod (by simp [Nat.mod_one])
  rw [he] at hw
  have hfirst := firstOf_congr hM hl
  have hle : firstOf lo M (m%M) ≤ m := by rw [hfirst]; exact Nat.le_trans (Nat.add_le_add_left (Nat.mod_le _ _) _) (by omega)
  have hmem : firstOf lo M (m%M) ∈ rows.map Row.first := by
    rw [hc,cover]
    exact List.mem_filter.mpr ⟨List.mem_map.mpr ⟨m%M,hw,rfl⟩,decide_eq_true (hle.trans hh)⟩
  obtain ⟨r,hr,her⟩ := List.mem_map.mp hmem
  obtain ⟨⟨_,_,hbound⟩,hout⟩ := hs r hr
  have hrepr : m = r.first + M*((m-lo)/M) := by
    rw [her,hfirst,add_assoc,Nat.mod_add_div,Nat.add_sub_of_le hl]
  apply hn
  rw [hrepr]
  apply hout
  by_contra h
  have := Nat.mul_le_mul_left M (Nat.le_of_not_gt h)
  omega

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def CatGap (xs : List ℕ) (m : ℕ) : Prop :=
  ∃ x ∈ xs, ¬ (OMA.S_oeis_a088647.concatenate x m).Prime

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem catGap_width {d lo hi : ℕ} {xs : List ℕ}
    (hlo : 10^(d-1) ≤ lo) (hhi : hi < 10^d) (hd : 0 < d)
    (h : ∀ m, lo ≤ m → m ≤ hi → gap (10^d) xs m)
    (m : ℕ) (hl : lo ≤ m) (hh : m ≤ hi) : CatGap xs m := by
  have ha := (Nat.lt_digits_length_iff (by decide : 1<10) m (k := d-1)).2 (hlo.trans hl)
  have hb := (Nat.digits_length_le_iff (by decide : 1<10) m (k := d)).2 (hh.trans_lt hhi)
  have he : (Nat.digits 10 m).length=d := by omega
  simpa [CatGap,gap,OMA.S_oeis_a088647.concatenate,he] using h m hl hh
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def xs0 : List ℕ := [1, 3, 7, 73, 433, 607, 13381, 37279, 4800307, 1281054613]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem xpos0 : ∀ x ∈ xs0, 0 < x := by simp [xs0]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def rs0 : List (ℕ × ℕ) := [(19,18),(23,12),(29,24),(31,16),(37,30),(41,13),(43,40),(47,35),(53,19),(59,52),(61,1),(67,29),(71,32),(73,7),(79,33),(83,18),(89,15),(97,96),(101,92),(103,27),(107,33),(109,45),(113,80),(127,55),(131,44),(137,20),(139,15),(149,29),(151,115),(157,125),(163,27),(167,37),(173,133),(179,90),(181,179),(191,81),(193,139),(197,19),(199,69),(211,117),(223,177),(227,192),(229,156),(233,100),(239,40),(241,77),(251,115),(257,188),(263,39),(269,150),(271,5),(277,276),(281,130),(283,90),(293,31),(307,99),(311,178),(313,179),(317,197),(331,236),(337,322),(347,328),(349,281),(353,152),(359,30),(367,113),(373,326),(379,126),(383,66),(389,326),(397,62),(401,336),(409,215),(419,212),(421,390),(431,136),(433,289),(439,28),(443,415),(449,299),(457,379),(461,131),(463,269),(467,201),(479,327),(487,338),(491,457),(499,121),(503,388),(509,479),(521,454),(523,329),(541,343),(547,461),(557,200),(563,361),(569,107),(571,460),(577,312),(587,75),(593,160),(599,159),(601,426),(607,132),(613,443),(617,59),(619,15),(631,285),(641,255),(643,221),(647,24),(653,24),(659,518),(661,94),(673,213),(677,664),(683,42),(691,517),(701,104),(709,260),(719,36),(727,247),(733,718),(739,420),(743,140),(751,402),(757,70),(761,522),(769,399),(773,171),(787,759),(797,291),(809,261),(811,755),(821,27),(823,372),(827,257),(829,253),(839,78),(853,203),(857,507),(859,641),(863,588),(877,539),(881,433),(883,448),(887,342),(907,90),(911,544),(919,585),(929,19),(937,804),(941,484),(947,123),(953,630),(967,630),(971,144),(977,604),(983,676),(991,950),(997,932)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem rule0 : (rs0).all (ruleOK 10000000000 510510 1281054614) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def rows0_0 : List Row := [
  ⟨1281381751,17079,1,0x89e417aa⟩,
  ⟨1281471841,17079,3,0xaba4368f0000004108841b4000000c1ae01e5⟩,
  ⟨1281531901,17078,5,0x2a13822231e00000042cb871d0000000da6e188300000050fc855e8000007c0a410df⟩,
  ⟨1281561931,17078,5,0x8c1bde0402300011addf80f2e0000001a3e4206f000000216880c600000055e26026c⟩,
  ⟨1281141511,17079,3,0xbf60344f000003714a82a04000000926a0069⟩,
  ⟨1281171541,17079,3,0x22c643f0400000050fb8b2ac0000031caa1ef8⟩,
  ⟨1281201571,17079,4,0x38fb8edc400000196a82599000000203a8569000000231a614d7⟩,
  ⟨1281291661,17079,2,0x113a09a0e0d800000596f00e82⟩,
  ⟨1281414091,17079,4,0x52b90f9080007d1e02018c3000000581982e98000000e26005da⟩,
  ⟨1281444121,17079,4,0x21680b52c00000160702ad90000007d6a88514000000e3e41e9b⟩,
  ⟨1281534211,17078,5,0x1bf4723c4500019fadb98a35400000342e812d60000009cf802bb4000000b2640272⟩,
  ⟨1281564241,17078,2,0x4e3a0961000000158201e42⟩,
  ⟨1281083761,17079,8,0x35f081063c0000009ff23f030000001fac8eea4000000c462379300000023f88b910000000bf702b8e0000001fe90525000000084ae04e4⟩,
  ⟨1281173851,17079,3,0x2a4a61bfa000001df1c040d400000156a009d6⟩,
  ⟨1281263941,17079,5,0xbf64427700000037eb0deb400000373aa2cd60000003ed906914000001336c04dc⟩,
  ⟨1281354031,17079,5,0x4887263e33000000263c05d140000010d2216e900000039b8859f8000597adee0291⟩,
  ⟨1281393301,17079,5,0x2072e27ad0000002d38897d0000002632e16c7000000588b83978000000d7240988⟩,
  ⟨1281453361,17079,3,0x192203a0000000035180db100000052eb00d77⟩,
  ⟨1281483391,17079,3,0x9aac307b0000003628055d4000001d6200e36⟩,
  ⟨1281062971,17079,4,0x13160f88c50000000146222c720000002bb90a37c0000009c2c1717⟩,
  ⟨1281093001,17079,5,0x13eb23dfd00000028498f1d40000018c2818970000003089816ec00000081ea026b⟩,
  ⟨1281123031,17079,9,0x87ea41c500000048388df340000008c6832ad0000002ed889c6000000157ae1e1d000000221805028000002c0e813cc000000554a83530000002072204ad⟩,
  ⟨1281213121,17079,10,0x3a280e2f4000001882833010000def02a0c1240000010bac25e5000000414b0647400000163640ede00020b296882a40000000aee408670000007fdc8135c00000089e600f2⟩,
  ⟨1281303211,17079,6,0x45f80bda4000000d7262f0100000026a908f180000007f640f200000004aaa02a18000006fab2090c⟩
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem checked0_0 : CheckedRows 10000000000 510510 1281054614 9999999999 xs0 rows0_0 :=
  checkedRows_sound (w := 17079) xpos0 rule0 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def rows0_24 : List Row := [
  ⟨1281460291,17079,3,0xf76840e200000023180a334003d42d1a80f99⟩,
  ⟨1281550381,17078,0,0⟩,
  ⟨1281099931,17079,8,0x6edc8c8a8000000a5e42ec20000005e5a8a398000000c2e811fe000000b5ec042e8000006b6e00a3200000032da023f400060d51640794⟩,
  ⟨1281129961,17079,1,0x12d6403c8⟩,
  ⟨1281220051,17079,6,0x4a180fedc000000a2e83da200000037d88a6b000000099a412bc00000053d98264800000256b00876⟩,
  ⟨1281250081,17079,9,0x1286e42b20000002e4b8ff7c0008d5f5a02c040000005a8989680000000d9ae250900000023fb0623800000453e616ec0000004a78055f8000a9a41a20dda⟩,
  ⟨1281280111,17079,5,0x266ee3adc0000001fa98c45800000120a01a9b000000258b857bc0000012aa00df8⟩,
  ⟨1281370201,17079,4,0x35c9854f40000010e2a0ab100000027e800d44000000b2ac0306⟩,
  ⟨1281432571,17079,3,0x18d61372291000000070ec0525c0007216f620d43⟩,
  ⟨1281492631,17079,6,0x5ccc905b400000162ae3caa00000036690ab3000000224f020a3000000483a827000004b1fee206b3⟩,
  ⟨1281522661,17078,7,0x117a242480000014aea8e900000000f1682e3e0000002eaa8b4040006b2cca41a1e0000cdb93a058940000027768128c⟩,
  ⟨1281102241,17079,4,0x578a8caac00000261a429db00000047c9887840000019722137e⟩,
  ⟨1281132271,17079,2,0x3a8806840000004cca00381⟩,
  ⟨1281162301,17079,2,0x1199a8a95c0000059c62284a⟩,
  ⟨1281252391,17079,5,0xbaa23c150000004b598ed14000000b262181000000020d8050d000000084ae0797⟩,
  ⟨1281342481,17079,3,0x1ed6a32e5000000bae90859000000106680fa4⟩,
  ⟨1281407161,17079,4,0x414a0bdcc0007e7e6a02ca2000000e25a098d8000014ac220c59⟩,
  ⟨1281437191,17079,3,0x962e2f8e0000004c79076200000016de404d1⟩,
  ⟨1281527281,17078,8,0x758b0dbf8000000aa2232ed00000367eb8a9ac000000e96c16c9000000993c8478800000310b20bd30000002819821180000011dee05c0⟩,
  ⟨1281106861,17079,6,0x2c080fc9400000084a02ba10000002a8888fac000013c2e4225f0000004c78885ec00000125e4072d⟩,
  ⟨1281196951,17079,2,0x2ed98fb500000033b6a2290⟩,
  ⟨1281257011,17079,7,0xa3603b0a0000004ecb8ac6800000513e22948000000293809ea0000001db6c25380000002c7b00660000002c3600067⟩,
  ⟨1281287041,17079,6,0x22a9101f00000073ca63de1000000224809d44000004666025d800000042ea87598000000b03012ed⟩,
  ⟨1281377131,17079,8,0x6e6910a90000000b02234a60000003b990cb340000048fa232a6000000a3a8094dc000000d4201ac900000045ec066480000014de20ee9⟩
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem checked0_24 : CheckedRows 10000000000 510510 1281054614 9999999999 xs0 rows0_24 :=
  checkedRows_sound (w := 17079) xpos0 rule0 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def rows0_48 : List Row := [
  ⟨1281416611,17079,8,0x2fdc901ec00000487a03f400000002e5a8fc440000009aa2334300015956d88a664000000c7b028b000000096fa8750c0000027b201899⟩,
  ⟨1281506701,17079,4,0xd2690eb200006e930e22f3b000000293a87c1c00000d46f003ed⟩,
  ⟨1281086281,17079,5,0xf3e223b100000027e904d3000000098300c380000003fbc82bd000000789ec0858⟩,
  ⟨1281146341,17079,6,0x3cfc0fba000000123ae3a8600000023fb8b594000000b93020460000007d1a82d60000000aee003d3⟩,
  ⟨1281176371,17079,5,0x9460409b000000323809720000000aba622730000004a7885854000001ce2a0f13⟩,
  ⟨1281266461,17079,7,0x65e6e3c7a0006600a7a0e79c000000c2f23084000004104c09a8c000001502422990000004fa887ef40000009d660eea⟩,
  ⟨1281296491,17079,4,0x38988f1240000011de22e54000000d9888a0b4000001882e1069⟩,
  ⟨1281326521,17079,6,0x39398db54000000c2e82545000000786b874ac0000009c2618e90001505be882804000000a4e809bd⟩,
  ⟨1281388891,17079,5,0xb564304a0000002df90a5d8000001e0e028a8000000bae986bb800007b3bea061b⟩,
  ⟨1281478981,17079,6,0x57890e5d000000339f03965000000369a896e8000000b572223d00000042cc07f28000515d0220597⟩,
  ⟨1281539041,17078,6,0x36680f5080000074ce6367900000022488bbf0000000d76a1f17000000284a056b8000000ec2c0276⟩,
  ⟨1281058561,17079,7,0x120a63d350000002a880e5f00000011ba62fdf000000297a881a80005132a281ff4000000428b84cbc00000089e40540⟩,
  ⟨1281148651,17079,5,0x668ea3ea700000047a88f85c00000184b02d180000005c9a8662400000088a21695⟩,
  ⟨1281178681,17079,3,0x14720263300000070e886bcc000b578c681a1f⟩,
  ⟨1281208711,17079,4,0x7b5b0fd6000000085a438b8000000743989cec000001bce60519⟩,
  ⟨1281298801,17079,5,0x123a4276c00000032498883000000887ee13af00000039bb021c400000143e00566⟩,
  ⟨1281423541,17079,7,0x84aa3dd700000022288ec2400000080f022d8000000258a06e4c00029290a61a10000000483b0641000049fd2600fc4⟩,
  ⟨1281453571,17079,5,0xe9e22f3500000049a90b548000000d9a225550000001fd8056040000011ba60010⟩,
  ⟨1281483601,17079,3,0x114a22a040000002c0c83efc000000e3ea0bd2⟩,
  ⟨1281063181,17079,6,0x2549909ac000000c8302d0900000048ea86c1c000000aee80d970000009c3882b40000019912006aa⟩,
  ⟨1281153271,17079,3,0x9d6a38f500000042cb06ab0000001fb28113e⟩,
  ⟨1281243361,17079,6,0x45688c3bc000001b7a02d430000049cb88a94c0003aa9f6822e1000000306a047a000061483a400bb⟩,
  ⟨1281303421,17079,4,0x20db8f5d00000011bb03b99000000320884028000000f9200fdf⟩,
  ⟨1281333451,17079,8,0x59f89056000000302703a2e000000384c0e31000000138e6302000000023fc84de400000156a01010000000429b030a8000000a4ee0812⟩
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem checked0_48 : CheckedRows 10000000000 510510 1281054614 9999999999 xs0 rows0_48 :=
  checkedRows_sound (w := 17079) xpos0 rule0 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def rows0_72 : List Row := [
  ⟨1281428161,17079,6,0x492a854d000000117e212c000000036690396000000083240e0d0000006e3981f38000003086200b4⟩,
  ⟨1281518251,17078,4,0x254889ab0000000926c136c0001f892f904cac000001cae60e0b⟩,
  ⟨1281067801,17079,5,0xbcec300c0000002b2b0243000000098e208c7000000474c8143000000158320016⟩,
  ⟨1281097831,17079,6,0x43488eafc000000d06630f1000000509c06f74000000f3ee199100010de17882de4000000a1600a9a⟩,
  ⟨1281187921,17079,2,0xcbcb0ecb000000084e418db⟩,
  ⟨1281217951,17079,8,0x293680f87c00000090223aa000000035088d564000003d5aa31b000000027e90a368000000ca641eb600000022ab84a580000008ab00b06⟩,
  ⟨1281247981,17079,8,0x3a580d1180000014724326800013116898c7380000010b26318200000095a98b9a400092890a01b2c00000290da035c0000000ee600748⟩,
  ⟨1281338071,17079,5,0x259b033a3000000285a89540000001922624be00000022e908b44000000c7a618a4⟩,
  ⟨1281400441,17079,4,0x2d6a0f25c000001526c33c800000026aa8a3f800000083660c10⟩,
  ⟨1281460501,17079,5,0x13b2040ab0000009c08897d000000347ee166f0000003ceb02a540000015da40209⟩,
  ⟨1281490531,17079,4,0x798b8f7ec000445a9e23c2c000128c0c888038000001b02a08d2⟩,
  ⟨1281070111,17079,2,0x326b0b89c000000c3ee2bc9⟩,
  ⟨1281100141,17079,4,0x377480d4fc00000162281bd300000021290580400000084e404e7⟩,
  ⟨1281130171,17079,5,0xf86a31d6000000c75a891bc000001646a20c6000000d35c071140000009522183b⟩,
  ⟨1281220261,17079,4,0x31798c07c000000f6a22ae8000000384909660000001516422d0⟩,
  ⟨1281310351,17079,3,0x7e22263a0000ea654a84dac000000e3e201dd⟩,
  ⟨1281439711,17079,4,0x36fc10650000000f76034b500000054088c900000000a4e81908⟩,
  ⟨1281499771,17079,5,0x87e8410e00000058d90ea4c00000097a432b2000801f0cc87e8c000001a0241b54⟩,
  ⟨1281529801,17078,6,0xe2a88b26800000084a62084000119b7a9059dc0000008fe0124500000053a80359c00000162a600d4⟩,
  ⟨1281109381,17079,7,0x11bb03e3f000000be5b0f000000002042236ca0000003f0b8da1c00000098e22395000000e52a04b04000000d42e02e1⟩,
  ⟨1281139411,17079,3,0xea2232a200000021688820800000104261de8⟩,
  ⟨1281169441,17079,2,0x53398b464000000f76c2564⟩,
  ⟨1281259531,17079,9,0xb3223b2900000072588ebd8000000916635ab0000002d6a0ae90000000e9e62770000000366a0796c000000b7f013ec000000b4f902794000000aa2607dd⟩,
  ⟨1281349621,17079,5,0x17b9a025da0000002bbc896640000007e261663000021f23903d5400000162a401d7⟩
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem checked0_72 : CheckedRows 10000000000 510510 1281054614 9999999999 xs0 rows0_72 :=
  checkedRows_sound (w := 17079) xpos0 rule0 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def rows0_96 : List Row := [
  ⟨1281384481,17079,5,0x49972340e000002bd498c95c00000125661c8a00000038f884c5c0000014c3010c9⟩,
  ⟨1281474571,17079,4,0x53d88a89c000000c8ee272b000000938a83a24000000c56c0166⟩,
  ⟨1281564661,17078,6,0x3fb80b71c00000df4622560000000441808a80000000c5f215670000004b8c036dc0000024e6803a1⟩,
  ⟨1281114211,17079,6,0x227c0f06000000120a8363d00000036c888f08000000dbe0123a000000231b83f6c00000083220616⟩,
  ⟨1281144241,17079,2,0x42c888510000000a22018a3⟩,
  ⟨1281234331,17079,4,0x34e88f1a0000004d86a18dd00000053d884d600000012aa006e1⟩,
  ⟨1281264361,17079,1,0xc2e02727⟩,
  ⟨1281294391,17079,5,0xf3ae1baa0000012ceb0557400000123aa0f5c000000419981f30000007d7e603c2⟩,
  ⟨1281446851,17079,6,0x90c3e90e9fc0003ddb360339a0000003e7c8c8a4000002e1ee0a60000000332981e6000000084e801e2⟩,
  ⟨1281506911,17079,2,0x591a0ef64000000926a0760⟩,
  ⟨1281536941,17078,4,0x24ec0fe1c00000095203d32000000495902458000000ba2a0579⟩,
  ⟨1281116521,17079,9,0x126a040bb00000079480dcb800000089f234b200000062dc0c6a8000000db2027dc0000003ceb09f44000003cda01a48000047f16a0344c00070dae200077⟩,
  ⟨1281146551,17079,5,0x120e437de00000099b98cd1c000000ea283035000091f2380a8e4000000a368096b⟩,
  ⟨1281176581,17079,4,0x42f9904840000020f2a241a00014a7c4c0598c000000e9620b11⟩,
  ⟨1281266671,17079,3,0x1047224bd0001080b3905358000002eeea0a2e⟩,
  ⟨1281356761,17079,3,0xf1a03a34000000227a8c918000000a36621e1⟩,
  ⟨1281396031,17079,4,0x35cb8f474000000dbea3a5b00000022280b48c000000dfa40ffd⟩,
  ⟨1281486121,17079,5,0xd76e40db0000003158901f400000097a42488000000710a8757c00096e44620017⟩,
  ⟨1281546181,17078,4,0x342c0c04c00000147a02e60000000da08064000000010a2616f2⟩,
  ⟨1281065701,17079,5,0x65c4f2c38110000004ac80945c000004a7a6243d0000003a5806ed8000000caa005aa⟩,
  ⟨1281155791,17079,4,0x1904a0754800000129240e2e0000002ed9038200000011d200a0b⟩,
  ⟨1281185821,17079,6,0x51088f308000001c2ee309a000000e19a07cf000048aebf21c2000017c75d905ba000000146241298⟩,
  ⟨1281215851,17079,8,0x645ef790c0c8000000c824250c00000031eb08b0c000001a7b00ffa0000004b5802ae00000009fa20aa60000002ab80229000000c9f220829⟩,
  ⟨1281305941,17079,6,0x55e98f328000000da722b7500000034298946c0000017ba21b2a000000240901630000000aaf2001f⟩
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem checked0_96 : CheckedRows 10000000000 510510 1281054614 9999999999 xs0 rows0_96 :=
  checkedRows_sound (w := 17079) xpos0 rule0 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def rows0_120 : List Row := [
  ⟨1281463021,17079,3,0x9fa23953000000260809aec00000126a6135e⟩,
  ⟨1281553111,17078,6,0x45fb8e430000001532c2bc800000023f88a2a000000089e01d93000000389984d0800000207e80519⟩,
  ⟨1281132691,17079,7,0x19ee2411d000000671c8cac800000094642df50000002aea0947400000081221e79000000578a01c0800000100a20120⟩,
  ⟨1281192751,17079,4,0x4b888ea20000001652c2ed70000b765c88987c0000009172062c⟩,
  ⟨1281222781,17079,5,0xb92c3a16000000303a89b78000000da6c1eb500000020390602000027999a60558⟩,
  ⟨1281312871,17079,5,0x171a4414c00000020398d1b8000000f9e620c60000009efa847f40000012e2c0d1f⟩,
  ⟨1281342901,17079,8,0x32a90f6f00000018b6e38d5000000384a8d9b0000000e6ee2e78000000882a885e00000020f281c7d000000254a04d700000016f6000a8⟩,
  ⟨1281372931,17079,5,0x6a399683792000000dac90ddd800000081e011ba00000020c881830000000dfae001f⟩,
  ⟨1281435301,17079,1,0x13ea020b1⟩,
  ⟨1281525391,17078,4,0x3e7c10a04000000b03041800000004cd98246c0018071b64025f⟩,
  ⟨1281074941,17079,2,0x5136d7b8bd28000000ef3002e2⟩,
  ⟨1281104971,17079,9,0x14c603ed300000054fb0c0300000012b202f280000e5cd990a9e80000007e241610000000573804e700000011f2609d70000008fdc81adc00000087ea0493⟩,
  ⟨1281195061,17079,7,0x918712a3f3d00000092f80b150000001186020be000000518b06fdc000001c2e21998000000227905610000000d8a00e65⟩,
  ⟨1281225091,17079,5,0x80e6429700000026788ec3800000084ee223300000055e805f5c00000260ea09ed⟩,
  ⟨1281255121,17079,3,0x6a0ee321ff8000166451a03f080000012d6a0664⟩,
  ⟨1281345211,17079,3,0x9160344700000022a80814800000168e204db⟩,
  ⟨1281469951,17079,5,0x131f03e9000000035ca8f488000000df643b6f00000045e989f58000000a4e608fc⟩,
  ⟨1281499981,17079,5,0x37ae440e7000000e51c0ecb00005a99b202eba0000003a7a0b1b40000013b241949⟩,
  ⟨1281530011,17078,8,0x12b9a0b9c0000000c0ec2e0800000032380b5b00000010a302d54000000294a0b194000000bf6615c1000000224a8299c000000aa2406f7⟩,
  ⟨1281109591,17079,6,0x234a8f064000000e4e234b900000075c807854000000e8a81b090000002319850f0000620402a1405⟩,
  ⟨1281199681,17079,4,0x25190f1fc000a1670e82682000000258809178000000a16a14bb⟩,
  ⟨1281289771,17079,1,0x98ea1ab8⟩,
  ⟨1281349831,17079,4,0x578b8ab38000000d72a21d900000026a8038b0000001f2a803c3⟩,
  ⟨1281379861,17079,5,0xd7c3728392a00000080780a2b00000008c6c23d90000004f7c84f080000014fee03f2⟩
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem checked0_120 : CheckedRows 10000000000 510510 1281054614 9999999999 xs0 rows0_120 :=
  checkedRows_sound (w := 17079) xpos0 rule0 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def rows0_144 : List Row := [
  ⟨1281413167,17079,6,0x2d398ec780000015160320a00000026798a028000000c82c0ff9000000555a807440000016bae00bd⟩,
  ⟨1281503257,17079,4,0x14c9ff80d63c000000a16a2d54000000378a8355c0000021e2607b4⟩,
  ⟨1281563317,17078,1,0x1a43032bf⟩,
  ⟨1281082837,17079,7,0x7b8263e250000002c790e5fc000000e122327f000002df998c260000000c2f02a35000001a2b90797c0000009162054c⟩,
  ⟨1281172927,17079,6,0x324b0dc040000011de2327d00000043888c230000000b2ae1d3e0000003328066a800001885ae12c3⟩,
  ⟨1281202957,17079,7,0xaca23dc6000000303b0d5f8000000f6aa329a0000006e480abb0000001e86622a20000005a3881890000000d06e00bb⟩,
  ⟨1281232987,17079,3,0xf3ac40aa000000578c8b7d8000001cb24084d⟩,
  ⟨1281323077,17079,4,0x3a8a8bb0000000104642b6900000e691a06be400000120a01985⟩,
  ⟨1281447817,17079,6,0x221909b80000000886a22a90000002d3a053a000000087ee04240000002b2a00d20000000d3a8025d⟩,
  ⟨1281477847,17079,4,0x52b88c07400000261b224d5000000389805e08000000cfe01671⟩,
  ⟨1281507877,17079,2,0x434a07f200000009c261939⟩,
  ⟨1281087457,17079,6,0x57290edf00000014aee2280000001749b88998001cd00ba61b73000002ad4a84cb8000000b9e00975⟩,
  ⟨1281177547,17079,1,0x1397ee0864⟩,
  ⟨1281267637,17079,3,0xeda627610000e5f97808ef00000008baa1215⟩,
  ⟨1281327697,17079,4,0x23190ef400000010a7027e5000000263b06ee800000138ec1ad6⟩,
  ⟨1281357727,17079,4,0x2ae90c2c40000009c2a2a6900000054f80a13c0000b452aa02a1⟩,
  ⟨1281390067,17079,8,0x3c598e7080000015562313b00000021290bcbc000000e6e82260000000c21c03fc0000000e6e60a7f00000027f982048000002f1b003e2⟩,
  ⟨1281480157,17079,2,0x4a7a8f7dc000000c3ea2bb5⟩,
  ⟨1281059737,17079,1,0x123b00729⟩,
  ⟨1281149827,17079,5,0x85a82fbf00000024598bb18000000d4201e52000000216a83b88000000f1aa06eb⟩,
  ⟨1281209887,17079,6,0x224b0fe480000038aae361300000036cb0c4fc000000f9ea0c7d000000332902bcc000001eb3205e4⟩,
  ⟨1281239917,17079,1,0xa2e0271d⟩,
  ⟨1281330007,17079,6,0x25880f6780000010b2634f6000000d6b88cdc400000156a625d4000000275808b240000009fe40f86⟩,
  ⟨1281360037,17079,3,0x129a232d1000000284a056fc000000a2a0044c⟩
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem checked0_144 : CheckedRows 10000000000 510510 1281054614 9999999999 xs0 rows0_144 :=
  checkedRows_sound (w := 17079) xpos0 rule0 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def rows0_168 : List Row := [
  ⟨1281399307,17079,5,0xc7a23adb00016923c88aa00000000ba2a1bc3000000675a03254000000c4620b30⟩,
  ⟨1281429337,17079,0,0⟩,
  ⟨1281519427,17078,4,0x2a880ff8400000b29a633ff0000002638051140000043d2c11de⟩,
  ⟨1281099007,17079,1,0x1f5b01a9d⟩,
  ⟨1281189097,17079,4,0x41fb08054000000e2621fcb00000022aa071f000000104e21aa2⟩,
  ⟨1281249157,17079,6,0x7fd88e170000695c66236b2000000384b0b324000000832a23f3000000812b06dac0000015ca806c7⟩,
  ⟨1281279187,17079,7,0x7e263147000001197a8a960000000d5a0239800000045280760400000158201b7f00000047c883990000002f1b0085c⟩,
  ⟨1281369277,17079,4,0xb3680cdc4000000a2e027f10000003b088814400000322a00b2c⟩,
  ⟨1281406237,17079,8,0x3a7a8f93400000104603d7d00000021688eac400000088a035c40000004afa0cec0000000cab0195d000000aa4881eb8000000c5e00422⟩,
  ⟨1281436267,17079,4,0x495a8c51c0000009528300700000075c905278000000a16a0dcb⟩,
  ⟨1281526357,17078,2,0x320888318000000df641002⟩,
  ⟨1281556387,17078,5,0x120e824c1000000588908b340000008aa2152e00000042f9026d80000013d660798⟩,
  ⟨1281075907,17079,3,0x90222373000000807a870300000021e6a0aa7⟩,
  ⟨1281165997,17079,7,0xb0223bc20000004aa90e328000000916a3094000000245c8b4800000013eaa28a300000171fa854080000027da20539⟩,
  ⟨1281256087,17079,6,0x3aab0e1f400000a192631ec000000275b0673800000099a0159a0000003e48037d40000037ae20094⟩,
  ⟨1281346177,17079,1,0x31a2034ac⟩,
  ⟨1281408547,17079,5,0x1196c3350000000212c0a0b8000558c7a21dc6000000266c873b80007390b200c66⟩,
  ⟨1281438577,17079,7,0xa16a428700000032388fc240000007fae396a00000022ec0acf0000000d9a41dad0000004c7985e480000012d6602df⟩,
  ⟨1281468607,17079,3,0x17120347d000000294a86c600000012bec0489⟩,
  ⟨1281558697,17078,5,0x17130429f000000d55b8b038000000bf622b7e0000004ac9067bc00000093aa098a⟩,
  ⟨1281138277,17079,8,0x324b10014000000b5a63d2900000040a90e7e0000000a2e038a40000d65d18070b4000000f6a6179d0001af4ea8041fc000000f1a206b4⟩,
  ⟨1281228367,17079,3,0xaee039cd0000001f88076f000000083221c68⟩,
  ⟨1281288427,17079,5,0xe960421b0000cc14cc0feb40000016a2439600000003c5988eb400003c40aa2223⟩,
  ⟨1281318457,17079,5,0x120e0152d000000410884ee4000001532213b8000000311a839100000014fec0d61⟩
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem checked0_168 : CheckedRows 10000000000 510510 1281054614 9999999999 xs0 rows0_168 :=
  checkedRows_sound (w := 17079) xpos0 rule0 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def rows0_192 : List Row := [
  ⟨1281415687,17079,1,0xdee028e6⟩,
  ⟨1281445717,17079,2,0x46e98709c00004882a21648⟩,
  ⟨1281475747,17079,5,0xbe6a16df000000263c050b0000000e9680afc0000003bcb822b4000000caa006fd⟩,
  ⟨1281055327,17079,3,0x1b0e2286900000ca1dc0736c0000011ba008f0⟩,
  ⟨1281145417,17079,3,0x88620f0600000070ba020100000008ba40769⟩,
  ⟨1281235507,17079,4,0x113a90c140000000bce02edd000000369906d30000000b2ac02db⟩,
  ⟨1281295567,17079,6,0x127107a0ce3c000000ee6429f900000041fa0820c0000008c6413b800000053fa037bc00000144200da7⟩,
  ⟨1281325597,17079,12,0x2dfb90224000000b0303c9400000032090ef940002bd85a6393c000000a7180d168000001ffa62fc0000000303a0a00400000089e821410000005aea06db4000009d17015fb000000530981ba400000087e00511⟩,
  ⟨1281392587,17079,8,0x245c0e36400000117e231cb00000021398a7b0000000952025400000d854fb0881000000ab62c1517000005447b0360c00000160660932⟩,
  ⟨1281452647,17079,6,0x17e0b8c0e524000000cca033fa000000ccb88c408000000b5aa23db00000092f9032e4000003512a0c88⟩,
  ⟨1281482677,17079,7,0x38e703582000000204a8bc0c0000015b301cfe000000ca2986c0c000000baac0a58000000281c01dcc000004a9ea0328⟩,
  ⟨1281062257,17079,2,0x2dfb8b1dc000000fda600b6⟩,
  ⟨1281092287,17079,4,0x234a8d89400000176e0299b000000234b0679c0000079eee142c⟩,
  ⟨1281122317,17079,4,0x2c7c8eb400000082f6a17fe000000240a047b400000328a40d2d⟩,
  ⟨1281212407,17079,6,0x4d6c902780000009fe633b6000000315a0c530000002acee26c20000003dab087f80000016f640555⟩,
  ⟨1281302497,17079,2,0x4109876880000015320098d⟩,
  ⟨1281454957,17079,4,0x1fd98ffc8000001d36c326100000047ab0bec8000000fd6419f4⟩,
  ⟨1281484987,17079,4,0x22e88c994000000d76013040000003f0a84374000000d5a80e1c⟩,
  ⟨1281515017,17078,4,0x441a0fc98000000d42016ae000000254b0521800000168ec0ca8⟩,
  ⟨1281094597,17079,4,0x21fa8980c00000513ea1c9600000030b803fe40000019ef00d28⟩,
  ⟨1281184687,17079,3,0x482ee36920000007d1909e780000011d201bd6⟩,
  ⟨1281274777,17079,5,0xa222407600000024e90dfb0000000dee026ea000000456a84a5c0000008c601135⟩,
  ⟨1281334837,17079,3,0x85a436f300000058d98be2c000000f9a82763⟩,
  ⟨1281364867,17079,4,0x40a80f87c000000833039eb0000009a2b8876400000203e410f3⟩
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem checked0_192 : CheckedRows 10000000000 510510 1281054614 9999999999 xs0 rows0_192 :=
  checkedRows_sound (w := 17079) xpos0 rule0 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def rows0_216 : List Row := [
  ⟨1281459577,17079,3,0x11de03f39000143d41a0ae940000012d602434⟩,
  ⟨1281549667,17078,2,0x26a90e89c000001a4281521⟩,
  ⟨1281099217,17079,7,0x849f56642440000007048903b0000003352c161500000023180293400000081320719000000204a80cec000003346802a9⟩,
  ⟨1281129247,17079,5,0x138ec40ac00000027e80c954000002462222210000002d5b077bc0006c3c3241507⟩,
  ⟨1281219337,17079,5,0x1ea642e91000000cd8b874ec00000125641c3c0000002bb8850ac000000c7b00920⟩,
  ⟨1281249367,17079,2,0x42998f2e000000278680fe3⟩,
  ⟨1281279397,17079,4,0x38f80c928000000f928171100000028a8820400002839be20143⟩,
  ⟨1281369487,17079,1,0x36d643f47⟩,
  ⟨1281404137,17079,3,0x1082a17ce000000542905cac000000a2ec03c7⟩,
  ⟨1281494227,17079,8,0x26a88fe44000000b5723ed300000053398c8300000007fa82a4500000020ca8a19c000002aca61cb5000000294b047680000008aa604fe⟩,
  ⟨1281524257,17078,6,0x38498fa40000000b5ae27bb0000003c6a06c700000009626194c000000618984838000002e4e209b5⟩,
  ⟨1281554287,17078,6,0x27588f7340000012564305a000000378808ec0000000b96818f7000000231882f58000001313009e7⟩,
  ⟨1281133867,17079,6,0x41098f76c00000374e039fa0000002f388d4e4000000b96425960000002c0989498000001652a0c8e⟩,
  ⟨1281223957,17079,6,0x50f90e6b000000135a0348e000000a5b98b9e000000125e6226c00000032498281c000000db280238⟩,
  ⟨1281314047,17079,2,0x25189086c00000097b004b6⟩,
  ⟨1281374107,17079,3,0xba2623f800000033c900b780000008fe20278⟩,
  ⟨1281406447,17079,6,0x2c462c80f10400000087e834d50000002e788d174000000c5ee27b200000067d906394000000886c052f⟩,
  ⟨1281436477,17079,1,0x2c4aa082d⟩,
  ⟨1281526567,17078,2,0x366a8a23400000149322824⟩,
  ⟨1281106147,17079,4,0x25180f134000000d42c2dcb00000039bb05edc000000b92a0c1a⟩,
  ⟨1281196237,17079,2,0x533c87ce0000000d8a00d43⟩,
  ⟨1281256297,17079,3,0xfb623ade00000035ca88df000000081e810a4⟩,
  ⟨1281286327,17079,9,0xec2641c7000000deba0f934000001a066306c00009d7f4a0b170000001196a2b1300000028a8088fc00000b50b22115000000491c044680000093cee015c⟩,
  ⟨1281376417,17079,1,0x1cb242ad5⟩
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem checked0_216 : CheckedRows 10000000000 510510 1281054614 9999999999 xs0 rows0_216 :=
  checkedRows_sound (w := 17079) xpos0 rule0 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def rows0_240 : List Row := [
  ⟨1281381247,17079,5,0x89263ed30000002d588db8c000004d1ee33bb000000441a8403000000098f005b9⟩,
  ⟨1281411277,17079,3,0x13eae3eb000000056c80b6240000008c6a0a11⟩,
  ⟨1281501367,17079,3,0xb02424150000001fe8878dc000000dbee0277⟩,
  ⟨1281531397,17078,7,0xb660389000000088a88cea4000000aa24311a000000227c0ad00000000e3f02301000000342b07d34000000f92c04e5⟩,
  ⟨1281561427,17078,2,0x1abba0fc640003a1b4f22fc2⟩,
  ⟨1281141007,17079,2,0x123fc05e5400000438e21666⟩,
  ⟨1281231097,17079,8,0x145da0f84800000083323a1b000000c03b0c6bc00000150222e450000003b6a0a574000000f16a1a6a000000996c835680000007fb000a3⟩,
  ⟨1281321187,17079,5,0xbb603fd300000039390e3f8000000c3e825ed000000483a08720000002f9642019⟩,
  ⟨1281415897,17079,7,0xb330321200000040290b1480000012d6e172200000041fa0405c000000c9260eac0000005558026f0000000b5b00193⟩,
  ⟨1281505987,17079,4,0x1d3e3790b610000000eda22b98000000e15b88ef0000001ce2e111b⟩,
  ⟨1281085567,17079,5,0x886037350000002e898d0a80000007f6033840000002c9888a080000020d2e063d⟩,
  ⟨1281145627,17079,5,0x832242ab00000025498e17000000104e02b4c0000003f0803e6c000000aae40c50⟩,
  ⟨1281175657,17079,7,0xb1e43c8700000096880cf680008cef4e02a33000001f2b887fcc000001e0e61b160000007dab84784000000b026043a⟩,
  ⟨1281265747,17079,3,0x1f4282e31000005954c031e0000005acaa02c3⟩,
  ⟨1281295777,17079,6,0x2f3b0c9240000011970309b0000005b2809c7800000163681fc5000001674983e3c000000b2a60bce⟩,
  ⟨1281325807,17079,4,0x54c98e8c80000007f6437730000001f8c04d9c000000b9260982⟩,
  ⟨1281420517,17079,6,0x58880764000000285ee1b3a000000ccc9063d8000000db260e790000005249824c00000051aa6075e⟩,
  ⟨1281450547,17079,2,0x25eb096ec00000094720768⟩,
  ⟨1281540637,17078,3,0x162ac400e0000003e1a80c2400000089320011⟩,
  ⟨1281060157,17079,2,0x30fc8b29000000168e40f96⟩,
  ⟨1281090187,17079,6,0x537a0ebc400000092683703000000213a09e18000000edb026d30000002638059240000007e2414c0⟩,
  ⟨1281180277,17079,2,0x116b86b8fac400090513e2156e⟩,
  ⟨1281270367,17079,5,0x251f0392c00000020ca8c20c0000007e222aeb00000052b80a954000004a9f206b3⟩,
  ⟨1281360457,17079,5,0x99a8380800000022e98de0c000506302e25b900000030b985e080005414de80404⟩
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem checked0_240 : CheckedRows 10000000000 510510 1281054614 9999999999 xs0 rows0_240 :=
  checkedRows_sound (w := 17079) xpos0 rule0 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def rows0_264 : List Row := [
  ⟨1281422827,17079,5,0x3b0d243ce40000004afa0e2a0000000c46034470000003bcb0369400000080e00958⟩,
  ⟨1281452857,17079,4,0x413a87f5c000000ec281d64000000ab59061cc00000479320992⟩,
  ⟨1281482887,17079,2,0x53788e09800000094680828⟩,
  ⟨1281062467,17079,3,0x104e43fde00000021f80fb40000000916232c6⟩,
  ⟨1281152557,17079,1,0xfee63da6⟩,
  ⟨1281242647,17079,0,0⟩,
  ⟨1281302707,17079,3,0xaca23f7100000028b98a89000000168e821ab⟩,
  ⟨1281332737,17079,9,0xc56a3f02000000696a0d31000000347ea2e74000000555a8b0f00000009d60250c0000005308034d80000009fa009ba00000033fa81ab800000165a00144⟩,
  ⟨1281462097,17079,4,0x4d490e7340000015ce2285a000157a25c082b0000003b1240dd3⟩,
  ⟨1281492127,17079,3,0x89e2353600000049588a1c400000096240fa4⟩,
  ⟨1281522157,17078,4,0x618a8eb80000001b8f2339c0000017f390c9140000007e201708⟩,
  ⟨1281101737,17079,2,0x245807cb000006c06ec1b28⟩,
  ⟨1281191827,17079,8,0x1334fcb8efc400000098e013dd000000326b8420c000000a2e60e87000000329a02f6c0000010bae0b64000000545c81b4c000000b262050c⟩,
  ⟨1281281917,17079,4,0x20d90e804000000cca62c31000000293b07a7c00000107e2036d⟩,
  ⟨1281341977,17079,4,0x71380cf1c0000015e2c218e0000004cda07950000000ef301e3e⟩,
  ⟨1281372007,17079,5,0xb262406500000252ba0a7c400000339f027790000002d3986d8c0000023ce61446⟩,
  ⟨1281438997,17079,6,0x203810560000000b3203a9e000002435a0d0f8000000bf622db00000002dfc8aa680000016de4104d⟩,
  ⟨1281499057,17079,6,0x27e88823c000001d6221c3300000062d8844d4000004a4e40d30000000222a81e90000000bf620487⟩,
  ⟨1281529087,17078,7,0x11bb23aa700000049288c35c000000d4202138000000834c06bf0000000d76e1acb000000852b81dd40000009820062e⟩,
  ⟨1281108667,17079,5,0x8d2627080000002938864d80000011862177100017af9b903b00000000ec2c05df⟩,
  ⟨1281138697,17079,5,0x926238340000016ceb8b95800000538641484000000384b835400000011f260657⟩,
  ⟨1281168727,17079,2,0x25190ef0800000085aa2516⟩,
  ⟨1281258817,17079,8,0x40280efcc000002056437810000009cf90c514000000b26430cf0000007ca88a968000002b22c28780000004a1805388000000aae6087c⟩,
  ⟨1281348907,17079,6,0x23180bb7400000157b024eb000000281b87a200000013de21a3100000035c9030fc000001736804ab⟩
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem checked0_264 : CheckedRows 10000000000 510510 1281054614 9999999999 xs0 rows0_264 :=
  checkedRows_sound (w := 17079) xpos0 rule0 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def rows0_288 : List Row := [
  ⟨1281440173,17079,5,0xdbe02c8e00000022e88a800000002f3e227b30000003b0805278000002dda80b9f⟩,
  ⟨1281530263,17078,5,0xb7e03ac90000004cd80bc080000007f622cc90000005188883880000010666153d⟩,
  ⟨1281109843,17079,5,0x8c6a2b2e00000047a807750000000952608f70000008489813a000000162a80141⟩,
  ⟨1281169903,17079,5,0x3beae2fde0000003dd88bb940000007e2e2ac30000038d69034200000017d2400d0⟩,
  ⟨1281199933,17079,5,0x569ec261e00000080fa88ca0000000c82c1428000000524884b74000002c9e60abc⟩,
  ⟨1281290023,17079,3,0x11d2033340000009c9884d3400000089e606b1⟩,
  ⟨1281320053,17079,2,0x227a0ca0c0000074260109b⟩,
  ⟨1281350083,17079,3,0x77fa460400f00000026080adac000003682217a9⟩,
  ⟨1281412453,17079,2,0xa26b0f9cc000000b1e42515⟩,
  ⟨1281502543,17079,6,0x7f788fcac00000df3663e4e000003a0a80dda0000000c2222da50000003898872a8000000da6601ee⟩,
  ⟨1281562603,17078,3,0x13366148500000089cb8476c00000147a20987⟩,
  ⟨1281082123,17079,4,0x48ea8846c0000017d2011e200062d449903df4000001eb22098c⟩,
  ⟨1281172213,17079,11,0x22cba2403b00000020c98ecb800000f27f03a0e000001250a8dcf8000001d0e835170000004fa90aa84000000892c1ce400000067198439c000001b9ac0f3f0000002949824f00000065f240067⟩,
  ⟨1281202243,17079,3,0xeda43f7400000023f90fb14000000b32c00ba⟩,
  ⟨1281232273,17079,2,0x2e8909ee4000000916c0f65⟩,
  ⟨1281322363,17079,4,0x88a90e5e4000000b96a3392000000465a0282c00000c60a2016f⟩,
  ⟨1281451723,17079,4,0x2f3a09c88000002e8221eae0001a3cd6907ab40005314fa41ddf⟩,
  ⟨1281541813,17078,4,0x3e6a8f92c00000085a23bac00026a44fa8b1800000100ee01339⟩,
  ⟨1281091363,17079,4,0x483990160000007b2f01fd7000000530a023540000009520031e⟩,
  ⟨1281121393,17079,5,0xc0f03a0200000027fc8e72c0000015324335800000030ba8691000000153e2137e⟩,
  ⟨1281211483,17079,4,0xed298fadc000000fd62334100000049ab89b0800000138ee1d0c⟩,
  ⟨1281241513,17079,6,0x3f688e8a8000001bcb02def0000030bc80806c000000fd68140a00010f8e69025140005f9026406f1⟩,
  ⟨1281271543,17079,3,0x1c4282a3200000026aa067bc0000024be011d4⟩,
  ⟨1281361633,17079,4,0xa85907af4000000ba2a13040000008e1a8380c00000235600b0a⟩
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem checked0_288 : CheckedRows 10000000000 510510 1281054614 9999999999 xs0 rows0_288 :=
  checkedRows_sound (w := 17079) xpos0 rule0 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def rows0_312 : List Row := [
  ⟨1281398593,17079,5,0x115a229490000008afa89cd40000185264215b000000fc280247c0000008aa40087⟩,
  ⟨1281428623,17079,5,0x5d4ae33a2000002610807fd8000000a5221df500000052b803a2c01550e796c0a11⟩,
  ⟨1281518713,17078,4,0x4e388fcd0000000bf641343000000491804128000000e26605f5⟩,
  ⟨1281098293,17079,6,0xc21910654000002ec6638ad0000010d0c8cfb4000000f6a631c900000035ca0255800000081220565⟩,
  ⟨1281188383,17079,3,0x16f6a41a40000008078099440000011ba01d68⟩,
  ⟨1281248443,17079,3,0x16f72232500000033c986d18000538f6a40324⟩,
  ⟨1281278473,17079,6,0x3aba8c2b4000000df6c2e030000002ab9052ec000010046a14440000005b7a0314800000123a608fb⟩,
  ⟨1281368563,17079,2,0x26e7dca08a08000001b160014e⟩,
  ⟨1281400903,17079,7,0x9fa6396800018e33a88be74000000837221e80000001f8b08700000c09b5a217800000002668857240000012be60e08⟩,
  ⟨1281490993,17079,2,0x4d198373c000000bce004d7⟩,
  ⟨1281070573,17079,5,0x135a0423500000051ec06eb40000018e66192e0000011f188252000000089e0084f⟩,
  ⟨1281130633,17079,6,0x33290e16c0000010d2834e600000032da8acdc000003092c2246000000224a87e7800000f1f6203ec⟩,
  ⟨1281160663,17079,4,0x486298e37c0000008d2e36c10000002edc0b45c000000d7660385⟩,
  ⟨1281250753,17079,7,0x5390f2e405b000000285a8e06400000168ea223600000027fb8726c000001246615f90000002e59854440000008c6813eb⟩,
  ⟨1281280783,17079,8,0x3cfa8f5a8000000952438670000004f5b8cb0400033c9b722cb70000c01ee8891bc000000aee214d200000070e881178000000832002a3⟩,
  ⟨1281310813,17079,3,0xc1a81f9e0000004f7c842c800000081e80a3d⟩,
  ⟨1281405523,17079,8,0x63688e8a80000022d2433a60000003f5a0a144000001556218da0000004c7a057e800000084a20e8c0000017e1a82528000000a2e6048a⟩,
  ⟨1281435553,17079,4,0x42e98fd6c000001256c29f90000002f998a0b400000089200a55⟩,
  ⟨1281525643,17078,5,0xc7b237ac0000002e4889838000000abae13f7000000203984b0c00000092640039⟩,
  ⟨1281555673,17078,6,0xdacc8daa400000921b023e80000002e5b06190000000ea220e2900000054c802de8000000fa6a0365⟩,
  ⟨1281075193,17079,1,0x19e243455⟩,
  ⟨1281165283,17079,3,0x47f302dae0000003e490262c0000046c620379⟩,
  ⟨1281255373,17079,2,0x2e7c0dfe800007d43a63140⟩,
  ⟨1281345463,17079,4,0x695c8887400000100aa1a8b000001ec8b05c80000000f3aa02a5⟩
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem checked0_312 : CheckedRows 10000000000 510510 1281054614 9999999999 xs0 rows0_312 :=
  checkedRows_sound (w := 17079) xpos0 rule0 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def rows0_336 : List Row := [
  ⟨1281414973,17079,8,0xd43c106400000007e2a2c1f0000003b6985b74000001d8680f9d0000004ecc027c80000014ae009e600000028ac00ab40000015ca601a9⟩,
  ⟨1281445003,17079,4,0x42a788df7c00000210b224dc000000306808fe0000001e6281e44⟩,
  ⟨1281475033,17079,5,0x150283c7e00000091480df940000012e2c2c55000000441c852a0000000a5e00948⟩,
  ⟨1281565123,17078,6,0x20c90e8b8000000c5e220b5000000636b0286000000159e208d90000003e6880c5c000000eaa201a5⟩,
  ⟨1281144703,17079,7,0x117a0425300000058a98c8cc00000128722f790000e7fda80270800000129ae05d100000058aa809c00000011b640100⟩,
  ⟨1281234793,17079,4,0x20c9888b000000168e01a14000000e22b026f4000004b02201ef⟩,
  ⟨1281294853,17079,4,0x659b8cd780005d674e02028000000212904f3c00000185ea0b38⟩,
  ⟨1281324883,17079,5,0xc2e0414c000000d0888e99400000084a62b1d0000002ed984bdc000000b9700ff1⟩,
  ⟨1281447313,17079,3,0xa4ea3e3700000028588c0e0000a493e640937⟩,
  ⟨1281537403,17078,4,0x9e73680e248000000f16431db000000bf4882be0000002572c05f3⟩,
  ⟨1281116983,17079,7,0x384ee3a610000002e880d990000002b1e01ef10000002aea06ed40000015ca40f800001133948032e40004ffd36007c3⟩,
  ⟨1281177043,17079,3,0x8368350a00000033fa06f9c000001b9260f6d⟩,
  ⟨1281207073,17079,2,0x2cac882700000016470193f⟩,
  ⟨1281297163,17079,4,0x7211f7b061e400000373a416e50000fedea804b44000001f4320060⟩,
  ⟨1281327193,17079,4,0x7a7888fb00000015262176a0000003e1885b7c000000892e0eaa⟩,
  ⟨1281357223,17079,7,0xc56c3fe2000000420b8c254000000f76c303900000077ca093d800000084e410c700000048380423400000135a00a95⟩,
  ⟨1281391873,17079,3,0x8fe43ebe0000004fe805c40000002786204cf⟩,
  ⟨1281451933,17079,5,0x9aac36ce0000002cf8863a4000000dfa60d7600000024eb832a800000b242005fc⟩,
  ⟨1281481963,17079,5,0xbf66391300000087890c834000001e8ea2cd500000028d887248000000a2a01b6a⟩,
  ⟨1281061543,17079,9,0xaca839dd00000031780c6c0000000cf2025b300000028b8889e0000000832820ec0000009aec06ea0000000aa24175b0001287ad982e04000002042e08ce⟩,
  ⟨1281091573,17079,9,0xfa643edf0000004a7b8ef4c000000e3e2331a00000037d98cb74000001426830900000002e490961400000162a01530000000203803b1400000160680819⟩,
  ⟨1281121603,17079,6,0x6178909dc000001462a31ce00000022188a968000000d72c1f51000000edbb86c80000000eda40df1⟩,
  ⟨1281211693,17079,3,0xc9243af200000032a9073f8000000ea220534⟩,
  ⟨1281301783,17079,4,0x2ca89028c000000b9603a79000000b3ac0d23c00000088602cba⟩
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem checked0_336 : CheckedRows 10000000000 510510 1281054614 9999999999 xs0 rows0_336 :=
  checkedRows_sound (w := 17079) xpos0 rule0 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def rows0_360 : List Row := [
  ⟨1281396493,17079,2,0x281890160000000c3ec26a0⟩,
  ⟨1281486583,17079,2,0x3b0a0ab70000743962e2062⟩,
  ⟨1281066163,17079,2,0x12292aa0f9e8000000c46438a4⟩,
  ⟨1281156253,17079,6,0x579b0f01400000125e0286d00000046da07cd000000120e80ee5000000203981c04000000dee80040⟩,
  ⟨1281216313,17079,3,0x417203e600000002ab80b63400000110682c11⟩,
  ⟨1281246343,17079,3,0x204a640b6000002e02c8f7000000017ea226c4⟩,
  ⟨1281336433,17079,1,0xb7e20e5e⟩,
  ⟨1281366463,17079,3,0x1cba82d0a000000263c04fe40000014ce20730⟩,
  ⟨1281458863,17079,3,0x102a2402b0000002ab80c9b8000000e2640a8e⟩,
  ⟨1281548953,17078,4,0xa02318c06cb4000000eaaa1a080000003e1c8335000023976240766⟩,
  ⟨1281098503,17079,7,0xc9aa3a0f00016b1b598e1ac00000097a822ba0000006c6987a4400000360a01adf0000003e4884994000000caa2090d⟩,
  ⟨1281128533,17079,5,0xbb623e7a00000054080f09c000001712e2b230000002c9b89888000000a0600952⟩,
  ⟨1281218623,17079,8,0x3e4080e9940000015b242f700000003aa90ad6c0007c7132211870000003f6904570000001556e10170000002f9b03e24000000aa2406ff⟩,
  ⟨1281248653,17079,6,0x3849108f4000000f3b0336d00000046dc0c1bc000000be6e2b2500000052490a2a800000099a01f4e⟩,
  ⟨1281278683,17079,1,0xf7722e45⟩,
  ⟨1281368773,17079,3,0x339ea1e5700000020c805f30000000a4e00fba⟩,
  ⟨1281408043,17079,8,0x67280f258000000e6e23022000000d5cb8aa5c000000cfee2a5a00000064180a7980000011962187400000020788514c0000015520040a⟩,
  ⟨1281498133,17079,6,0x17a2b0ebbc0000015e2227680000003da988ac4000000f76a0460000000581b808dc000007e1640027⟩,
  ⟨1281077713,17079,5,0x203c3ea41e30000006ed809474000000cfe820fd00000140da83d7800000a43620bb9⟩,
  ⟨1281137773,17079,1,0x96eee0152⟩,
  ⟨1281167803,17079,1,0x812e0316⟩,
  ⟨1281257893,17079,3,0x13122323b0000004c28820a8000000f9a401d4⟩,
  ⟨1281287923,17079,9,0x1b6f04083000000366a0d5900000022de22d230000008ebb0a364000004a7aa1d0d000000603b85d9c000001736415ed00000097e8022a00000009fae0304⟩,
  ⟨1281317953,17079,4,0x44f9903fc0000009aa024e700000044f8058d800000315ac018c⟩
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem checked0_360 : CheckedRows 10000000000 510510 1281054614 9999999999 xs0 rows0_360 :=
  checkedRows_sound (w := 17079) xpos0 rule0 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def rows0_384 : List Row := [
  ⟨1281382213,17079,4,0x89388a49400000822ae15d300000051c801ba800074919240182⟩,
  ⟨1281472303,17079,7,0x3932c2032140000004c290bfa8000000c8e22ede000143d21a06224000000b7f217300000002f390413000000894260a92⟩,
  ⟨1281562393,17078,8,0x7a9a8ed0c000001822e39d2000000384b0dd9c00000131e62f220000006fe988cd800000097a222d50000010ca807f34000003e9280ff7⟩,
  ⟨1281141973,17079,3,0x15b202b3d000000249a0ab9c00000088701fbf⟩,
  ⟨1281202033,17079,4,0xc5c98f0ac00000083722fc800000054288bcc8000000c1a81979⟩,
  ⟨1281232063,17079,8,0x28a98ef7c00000084e8330900000172b80b410000000dbea282b00009cb51909c8000000126a615fd00000037b8848dc0000010be411ca⟩,
  ⟨1281322153,17079,6,0x31188f4dc00040e7720398500000059180b650000001462c2a3f0000002ed882b4400000107e8042e⟩,
  ⟨1281352183,17079,4,0x249a0c348000000f3a827eb0000004b8a87830000000f76604ec⟩,
  ⟨1281444583,17079,5,0xca683b0d000000306b0d73c000001f4262e9a0000002e5b86cd4000000f1680fce⟩,
  ⟨1281534673,17078,2,0x2048091e0000000d5a0082d⟩,
  ⟨1281084223,17079,1,0x168e21cfe⟩,
  ⟨1281114253,17079,2,0x1545c0e8c800053f8760109d⟩,
  ⟨1281204343,17079,5,0x130ae33e7000000ecac0852000000083641fa6000000224a87ba0000000c82616d8⟩,
  ⟨1281234373,17079,4,0x294b0bd54000001336627db000000297c043b8000000dbe2071d⟩,
  ⟨1281264403,17079,2,0x1034a0ee84000000b1ee0a96⟩,
  ⟨1281354493,17079,5,0xb9243dd300000042f80bd380000048fa01703000000d0bb81568000000b5b000ce⟩,
  ⟨1281389143,17079,3,0x7e202420000001341b03dc800000081e409c7⟩,
  ⟨1281479233,17079,3,0x93a440770000008d0889994000000a1201a11⟩,
  ⟨1281509263,17079,6,0x2c0c10ad8000000f3a42fdd00000049aa09e9800000093ac0cb40000006e3c02658000000926407c8⟩,
  ⟨1281539293,17078,5,0xe9e23f0d0000004d4b8e58c0000028eaa2e440000005409076cc0000013b2400df⟩,
  ⟨1281118873,17079,8,0x35da8f128000000aee83ab300000045fb0a698000001082028390000014828861ec000000dfa617710000005fdc85950000000f1a41306⟩,
  ⟨1281208963,17079,5,0xaca435ff00000051ea8786000000143f00b9200000032db8232c000001f6a00066⟩,
  ⟨1281299053,17079,4,0x42f5b0fa50000002e4ea1cf800000022e883d4c000001f6720f11⟩,
  ⟨1281359113,17079,7,0x1712039900000004d680d6d00000010d2e34a3000000329909d1800000159e2179a00000024e8056b80000009c2c07e5⟩
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem checked0_384 : CheckedRows 10000000000 510510 1281054614 9999999999 xs0 rows0_384 :=
  checkedRows_sound (w := 17079) xpos0 rule0 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def rows0_408 : List Row := [
  ⟨1281393763,17079,6,0x2f9a0f3f8000000c7a237a900000047cb8c054000000f1aa2f6900000084288641800000124b003ff⟩,
  ⟨1281483853,17079,8,0x26690cd40000001e8f227fe00000058da096b4000000d0722280000000470983b30000001df2e07aa000000402900e1800000085a202ff⟩,
  ⟨1281063433,17079,6,0x37b88fe4400000156a23d9b00000216288db100000015e6234ee00000042eb83bf8000000a1720b34⟩,
  ⟨1281123493,17079,5,0xcab039e7000000761a0d3b8000002b8b2146a0000007d9a820b8000000aee2033a⟩,
  ⟨1281153523,17079,4,0x4ac90e6ac000000f1a0354a000000ddfb883ac000000b2a60abc⟩,
  ⟨1281243613,17079,5,0x14c644260000000221b8a310000001292a20c700000058d9069940003dd206012f9⟩,
  ⟨1281273643,17079,9,0x16ae82c890000007b5a8ad9c000000ba2627ca00009e285c08dcc0000019ee021b100060d72790775c0000008aa40d8e0000003628827bc000001e1a808e1⟩,
  ⟨1281303673,17079,6,0x2ed90e380000001a7e234230000003428085bc0000013ea21eaa0000008fdb857600000008d22061c⟩,
  ⟨1281456133,17079,4,0x323b8f7800006a790623b8f0000005a388e71400000089202611⟩,
  ⟨1281516193,17078,9,0x99e24206000000351990448000000c7a837400000004a4887780000001cfae1c5100000030b9852b0000000c7a20ce50000017d9c82a60000008ea300142⟩,
  ⟨1281546223,17078,7,0x126a03204000000212b8b4d8000000dee02a0100000032da0963c000000edaa23cd000000adac05910000000baaa12a0⟩,
  ⟨1281125803,17079,2,0x1feb859d0000000f16c05b7⟩,
  ⟨1281155833,17079,8,0x2049902c4000000dbe0352c00017b91c906f0c00000241a61ac400000085db86aa8000000b9e811420000002fdc83fb400000100a60fd1⟩,
  ⟨1281185863,17079,3,0xfd601ab90000004298063a40000007ea600c0⟩,
  ⟨1281275953,17079,3,0x15326428700000053a90d32c000000ccb225a8⟩,
  ⟨1281366043,17079,8,0x266a0d5300000042b6032520000005eea8c158000001d2ac2ed40000047b8c09eec000000f768249400000058d8885b0000000da6600d6⟩,
  ⟨1281405313,17079,1,0x9c260d39⟩,
  ⟨1281495403,17079,7,0x104e029e00000005c9a888180000009fa21a86000000203a857bc00000205640f2b00000055a80320800000088a805a7⟩,
  ⟨1281555463,17078,6,0x2d680c9b000000150b01a5e00000059f80599000000093aa0a7300000068f901198000012d1ea02a2⟩,
  ⟨1281074983,17079,3,0x85b03ae20000010b980b8f0000000916c09ab⟩,
  ⟨1281165073,17079,2,0x2e8a0695c000000cf200a5c⟩,
  ⟨1281195103,17079,8,0x2e888daa0000000c824349400000022e80c4ac00000093a0223a0000002c9a83f0400000089300e0c000000690883324000001eb640aae⟩,
  ⟨1281225133,17079,5,0xc0e239a000000025480cc74000000c2e62fca00000074da093d80000010b200282⟩,
  ⟨1281315223,17079,9,0xb5a4230c0000004139072a000000ec7aa1bc300000035c9868d0000001066012f700000053088432800000158260bd700000037da003e000000090220066⟩
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem checked0_408 : CheckedRows 10000000000 510510 1281054614 9999999999 xs0 rows0_408 :=
  checkedRows_sound (w := 17079) xpos0 rule0 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def rows0_432 : List Row := [
  ⟨1281381289,17079,2,0x73a98bce800000147240c09⟩,
  ⟨1281471379,17079,1,0x9ff03974⟩,
  ⟨1281501409,17079,4,0x3e4805608000000aba21543000000509802d040000011de00500⟩,
  ⟨1281531439,17078,6,0x2b2a9091c000000f9ac1d0a000000618b06fa000022cc4ea19010000001fd8860440000019eee132d⟩,
  ⟨1281111019,17079,3,0x1cfa23142000000b6cb0c0cc00000120e61c0d⟩,
  ⟨1281201109,17079,5,0x1046a3d7d0000003a798f21c000000ea2021550000003c6904fac000000aca802ec⟩,
  ⟨1281291199,17079,7,0x18db031e2000000639a8a160000000d06024a400000043890890c00000099e0153900022fe4790543800000123ac13f9⟩,
  ⟨1281351259,17079,8,0x41fb8fc980006243ca4373a000000429a89328000000b4e21d3e0000002d390602400000138e209a10000002168025e40000013eaa0106⟩,
  ⟨1281448279,17079,6,0x28188a01c000000c3e0276000000167190872c000000f16419d600000053fc85e880000028eb204b6⟩,
  ⟨1281508339,17079,8,0x2e4ea1a106840000008aae3b9100000025180ecf8000002272c345800000051c80c578000001292228290000004f1a090a4000488716423b6⟩,
  ⟨1281538369,17078,1,0x243e43cdd⟩,
  ⟨1281117949,17079,5,0xd7283623000000297889cd8000000c5660d75000000483a00bf0000000886602c5⟩,
  ⟨1281147979,17079,4,0x45eb8d8f000000130a635880000003b9a0c57000000150200234⟩,
  ⟨1281178009,17079,7,0xb3223f79000000554a8b084000000b2ac1f11000214c7ca06fc000000124b00d0b000000848980a7400000ba9e80235⟩,
  ⟨1281268099,17079,0,0⟩,
  ⟨1281358189,17079,4,0x3e1a8c1400000011ea8239900000026090831c000000a4f013a2⟩,
  ⟨1281390529,17079,4,0x45e88b888000000b66228e0000000204b08a58000000f1a21861⟩,
  ⟨1281420559,17079,3,0x14c6c3e5d0000005a3985f580000009faa0652⟩,
  ⟨1281510649,17078,6,0x7d1b0ea40000000e12633ca0000003a2b87408000002572019360001f7d66902d140000011baa0436⟩,
  ⟨1281540679,17078,1,0x98ee34de⟩,
  ⟨1281060199,17079,4,0x204809338000003a97020d10000002bb88591c000000c22207c9⟩,
  ⟨1281150289,17079,4,0x1faa102340000013ee633e8000000524c0952c000003e0300514⟩,
  ⟨1281240379,17079,4,0x7fe80e0d40000007fa62cf70000001fa9846c4000667d362030c⟩,
  ⟨1281330469,17079,2,0x50fa0945400000a73f219a7⟩
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem checked0_432 : CheckedRows 10000000000 510510 1281054614 9999999999 xs0 rows0_432 :=
  checkedRows_sound (w := 17079) xpos0 rule0 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def rows0_456 : List Row := [
  ⟨1281425179,17079,5,0x3b3f0286c000000249988a28000003b0f21de30000003e6886930000000c9a21885⟩,
  ⟨1281515269,17078,5,0x9fa63f1c0000001fe90da80000000aba4278d000000594c093cc000278552402ea⟩,
  ⟨1281094849,17079,5,0x8aa831f2000000249a8c0a0000000aae82b0100000110780a3c00000007e3202be⟩,
  ⟨1281154909,17079,0,0⟩,
  ⟨1281184939,17079,1,0x3e7243d51⟩,
  ⟨1281275029,17079,4,0x92088e9d4000bd32662299e00000030bc89794000000aba017f0⟩,
  ⟨1281305059,17079,6,0x203a8d0dc00000117aa304300000230090a868000000feea23d000000020da04be40002783c620ff9⟩,
  ⟨1281335089,17079,1,0x125e03532⟩,
  ⟨1281429799,17079,8,0x2e6d8b890a74000000caac3af90000002d6c0dc68000000c7a4343800000062fa8c29800001442661a530000002679858b8000001bff206ef⟩,
  ⟨1281459829,17079,2,0x713b8e92c000000832c28e6⟩,
  ⟨1281549919,17078,8,0x33298fdb0000000c0e03436000000245c8caf800000244702508000000785b08c8c000000d3a020540000004cda87698000000ccac1123⟩,
  ⟨1281069439,17079,8,0x323a10770000000bf6039720000002fd90e178000001e16a35e6000002228a08f18000000fda00f4e000000315a0323c0000019f6801d3⟩,
  ⟨1281099469,17079,8,0x3e99101dc0000009fa03c5200000078688ecec00000135a6311b0000007e9c0b8dc00000089f0253e000000c24a871ac0000007e2416d4⟩,
  ⟨1281189559,17079,8,0x1462e290ed8c00000207b238f800000047798dc2c0006e5ab602e300000004fa88839000000084a618a9000000c5ca850dc000001346a0a1b⟩,
  ⟨1281279649,17079,4,0x1031c902f0000000aba040900000006c080518c000000edae0998⟩,
  ⟨1281369739,17079,4,0xcfc3b98f8f0000005306830ac0000002d68070080000008ff20c36⟩,
  ⟨1281432109,17079,5,0x14ea236bc00000041388a71c00000215e42200000000596a83d4c000000de220d61⟩,
  ⟨1281462139,17079,2,0x410a8d254000001cbae0634⟩,
  ⟨1281492169,17079,2,0x2cf80e6680000014c643312⟩,
  ⟨1281071749,17079,4,0x81e88846c0000009fea1ac40000004b580238000000091620161⟩,
  ⟨1281161839,17079,4,0x960a8de44000000b3e61f7e000001073b06d00000000fee00983⟩,
  ⟨1281251929,17079,5,0x293242b7c00000022780a99c00053694202825000000420c05c940000063db00028⟩,
  ⟨1281311989,17079,5,0xc8ec363400000053090d37c0000011ba02f6a00000036288b42c0000008d2c2cd7⟩,
  ⟨1281342019,17079,6,0x27e98fb5c00000107e23bb5000000afb98c3840000010b2e2e5600000058aa03b580000013ee00b2c⟩
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem checked0_456 : CheckedRows 10000000000 510510 1281054614 9999999999 xs0 rows0_456 :=
  checkedRows_sound (w := 17079) xpos0 rule0 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def rows0_480 : List Row := [
  ⟨1281381499,17079,5,0x7fa23de20000004c2888900000000a1241c3c00000042fc0663c000000aaf207ed⟩,
  ⟨1281471589,17079,3,0x76e3fe01e71000000224b03ee0000953dda200ea⟩,
  ⟨1281561679,17078,7,0xb0243e66000000483b8f43000000099f039f5000000e04a0d18c000001046023e30000009a4984380000002962a0d68⟩,
  ⟨1281141259,17079,5,0xbe6a291500000042090809c000001ece21c2800000027e8029f0000000e2640489⟩,
  ⟨1281201319,17079,2,0x329803acc00041aa12a0d99⟩,
  ⟨1281231349,17079,5,0x99a42bc7000000270b063300000013fb00d980000009fc9022a8000002e1f0000d⟩,
  ⟨1281321439,17079,6,0x4f1a8e3c000000115b02a9d000000213a03f2400000099a00fa30000004fe880e9c00000102a60265⟩,
  ⟨1281351469,17079,7,0x7e263a0600000041fa0c05000000118602fb70000003a7c851a000000096260607000000f9cc0083800001886e400ac⟩,
  ⟨1281416149,17079,3,0x2e12030880000003208887c8000000fd6c1e10⟩,
  ⟨1281476209,17079,4,0x1acc5890d53800000117aa32b90000005968087f4000000c3e80b3f⟩,
  ⟨1281506239,17079,4,0x4b8a0fa48000000dee23d7e000000560b040f00000022b260aaa⟩,
  ⟨1281085819,17079,8,0x95cb0c1700000007f6e259100000040a907df4000000832217a00000003158849c40000013c6a0d9700000024e902658000000a4e002d9⟩,
  ⟨1281115849,17079,5,0x1862c41830000004a6b86c9400000153e60b6c00000084e981af8000000962803cc⟩,
  ⟨1281145879,17079,4,0x7858101e000052d85a83fcb00000022790a604000000d0a42513⟩,
  ⟨1281235969,17079,6,0xa92b904f00000023022282b000000245889a10000000baa421ef000000308c84888000000a5e40d14⟩,
  ⟨1281326059,17079,5,0x93a638e500000032d98bc6c0008f6e6a029990002d645fa08648000000ba2207ab⟩,
  ⟨1281388429,17079,6,0x22280f4180000009fe032c300000036fa0c970000001b0a2289000000181b9041540000031ca205e5⟩,
  ⟨1281478519,17079,4,0x2d3b8b25c000004ae6e1e31000000240a85a44000000b9f200a5⟩,
  ⟨1281508549,17079,3,0x2cda6236a00000028a8850d4000001e8e201c1⟩,
  ⟨1281538579,17078,5,0x2abea328800000053790b098000000b5aa13b600000025e984e6c000000e122025b⟩,
  ⟨1281118159,17079,4,0x324888b1c000001b6e21cc4000000d26a81d2c00000713240254⟩,
  ⟨1281208249,17079,5,0x120ae4101000000ea0a8f6cc000001052c3c1f00000054580b7c40000015b221d2e⟩,
  ⟨1281298339,17079,7,0x129e82d160000002609081a00000011de41ac40000003a8c057b8000001636612c5000198779b0285c000000a5ec0544⟩,
  ⟨1281358399,17079,7,0xa4e836bd000000407a8bd90000000edac2c8800000064190a4500000009468231700000053da87bc8000395bb2c0fc7⟩
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem checked0_480 : CheckedRows 10000000000 510510 1281054614 9999999999 xs0 rows0_480 :=
  checkedRows_sound (w := 17079) xpos0 rule0 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def rows0_504 : List Row := [
  ⟨1281397669,17079,4,0x5f0c8e2a0000000aaee28790000008ebc05b60000008dbf2148a⟩,
  ⟨1281427699,17079,3,0x12e222ba70000003b99882b400000102a609e4⟩,
  ⟨1281517789,17078,3,0xc562395800000046e88e470000000fd640f7a⟩,
  ⟨1281547819,17078,5,0xbce83aa500000044fa0e9c40000012d6e19ee0000004fe88487400000119620cfd⟩,
  ⟨1281067339,17079,6,0x37d90ea28000001736435c7000000213b88388000000c92a1b6200000028b906d28000000ee6418f9⟩,
  ⟨1281157429,17079,2,0x578a8f0340003fc3aa62b2b⟩,
  ⟨1281247519,17079,2,0x4fba81d9c0006b1e36205f0⟩,
  ⟨1281337609,17079,7,0x139d223f710000003f0b0be3800000178702f8b000000d43b0b328000000e4ec2a420000003bc988d74000000f1b20986⟩,
  ⟨1281404599,17079,2,0x5189858580000007eac0e40⟩,
  ⟨1281494689,17079,2,0x21fc80d724000000b2a42a99⟩,
  ⟨1281554749,17078,7,0x762243f96000000285a8baec000001a56e2d53000001482c099b40000047f22256800000045e98594c000000e1240a25⟩,
  ⟨1281074269,17079,9,0x2d3ee3a6d00000037880d37000000097a02de400019b03b9062cc000000d06417a90000006aa8855e4000001e9a20b870000004c29016fc000001472604f5⟩,
  ⟨1281164359,17079,4,0x2b2c8d90400000113622d6d000000224b07174000001f76c1360⟩,
  ⟨1281194389,17079,7,0x7ea83cbd00000041198eaf40000011f242f1d0000002e4c8ae2c000000832c25290000002e490268c000003a46807fc⟩,
  ⟨1281224419,17079,5,0xd8a026d200000042fa05ecc000000a3641353000000303b8456c00000225ae088d⟩,
  ⟨1281314509,17079,6,0x58aa8fca0000000a2242c9700000028ba8ac1000000084a01bde0000003a78851ec00000135321429⟩,
  ⟨1281436939,17079,6,0x267b1054c00000162261b110000003a5b06a540000007e3015070000003848838280000009266074c⟩,
  ⟨1281466969,17079,3,0x14c301e5e0000003899821c4000004ae700681⟩,
  ⟨1281557059,17078,5,0xcb6028180000005e18071e00000019e200bc30000009069010b8000000e970028f⟩,
  ⟨1281076579,17079,12,0x20d90f898000000b324380f0000003ab98d328000000bce43334000000d0298bf98000000b2721c860000002df904960000c34e2660ff8000000648b824900000014fe804c00000008b4b80c48000000c8ec0086⟩,
  ⟨1281106609,17079,6,0x2bb80f530000000b4e63c5e000000b6d80ea80000000812020670000003a89077cc000001ecf2020b⟩,
  ⟨1281196699,17079,10,0x4f581029c000000b4e83a8d000000c03a0dd38000000cf2a365600000075880d168000001b0ea2db700000053f88863c000006afa815a200000032d801fc800000102ae06b6⟩,
  ⟨1281286789,17079,4,0x44fa07cb40000015b2014d60000004d1b0456c000000e9e20188⟩,
  ⟨1281376879,17079,1,0x125e6222e⟩
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem checked0_504 : CheckedRows 10000000000 510510 1281054614 9999999999 xs0 rows0_504 :=
  checkedRows_sound (w := 17079) xpos0 rule0 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def rows0_528 : List Row := [
  ⟨1281384019,17079,6,0x117680ef4c0000012e223a8c000000249a8e598000000c1b210ed0000002678835b000000089e8049c⟩,
  ⟨1281444079,17079,7,0x25fa03f9c000000326a0f2a8000000a4e02e1700000030388927c000000b2ac1dcc000000482a831980008fd0f220868⟩,
  ⟨1281474109,17079,2,0x2ae80b844000001e62a0bdf⟩,
  ⟨1281564199,17078,7,0x14ce8400d00000022a80f3c4000001773036a900000047c9098a00000009d72242a00000035d807c7000000273e2104b⟩,
  ⟨1281083719,17079,1,0x1336e1b4a⟩,
  ⟨1281113749,17079,5,0x14922370c00000137aa0c038000000fda62d990000003b9a04d84000000eaa00076⟩,
  ⟨1281203839,17079,3,0xc2e4216200000022480424400000115a802d7⟩,
  ⟨1281293929,17079,0,0⟩,
  ⟨1281451009,17079,8,0x32999074400000125e24178000000c6f98fd6c00000153222c3700000026390a3940005cb5fa80d25000000f8d802ab0000001bb720778⟩,
  ⟨1281541099,17078,5,0x389e4388800000022e888b540000008866207c000000518a85df4000000ef300a34⟩,
  ⟨1281090649,17079,4,0x266b1044c000000c2ee4072000000482a0fbec0000015e200daf⟩,
  ⟨1281120679,17079,7,0x8fe23c20000000393a0ce4c0000010bee2fe700011863298a31c00042315261931000082c34901c78000000e4e80182⟩,
  ⟨1281210769,17079,5,0x15b2a31ea0000009c58073a4000000e3e814d1000000203c82224000000ba300000⟩,
  ⟨1281240799,17079,3,0x12b2a410600000039b98b9b000000130a20215⟩,
  ⟨1281270829,17079,7,0x87e62b0b000000497a89fec00000129f2261e000000315b069fc000002b2321a43000000204c037bc00000332e004ad⟩,
  ⟨1281360919,17079,3,0x95200e6b000000251981c90000001352c0279⟩,
  ⟨1281423289,17079,6,0x3aaa8de5800000099ac314d000000402b89d480006e988e025450000001feb05cf800000105220a08⟩,
  ⟨1281483349,17079,7,0x12b2a3d3700000020d80c9580000011b7028e400000031180862800000150221f3100000067ba066c000000099e812fb⟩,
  ⟨1281513379,17078,4,0x4a6b0b1ec0000009d6629c0000000758c009bc0000040522018c⟩,
  ⟨1281092959,17079,0,0⟩,
  ⟨1281122989,17079,7,0x1556c336400000029498cb10000000baa029dc000138e9fa02b30000000cca0096b00000035d8818500000077a2600e3⟩,
  ⟨1281153019,17079,2,0x378809e10000000c0e810ed⟩,
  ⟨1281243109,17079,4,0x384c0a7a8000000836624ca0000002caa88530000000ca660a72⟩,
  ⟨1281333199,17079,2,0x2c08834f0000000bce80cf5⟩
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem checked0_528 : CheckedRows 10000000000 510510 1281054614 9999999999 xs0 rows0_528 :=
  checkedRows_sound (w := 17079) xpos0 rule0 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def rows0_552 : List Row := [
  ⟨1281397879,17079,4,0x1ac6b8e5a0000001046234f8000000672a09150000000d7622184⟩,
  ⟨1281427909,17079,7,0x53aa43bac000160e6990dc00000000ea222ad1000000231988d00000000a4ee1ad1000000350a84f90000003d4300616⟩,
  ⟨1281517999,17078,7,0x3ef5f604230000000452b0ad400006d496e028cb00000022280920c000000a360244a0000002d9c85f88000000a06e0ddf⟩,
  ⟨1281097579,17079,3,0xc222268f0000002639083400000011b660418⟩,
  ⟨1281187669,17079,1,0xbe6231c8⟩,
  ⟨1281247729,17079,2,0x28c42b8103fc000000da600b10⟩,
  ⟨1281277759,17079,4,0x461b8af8c00000162a01f5b000001abba838c80000008bac0bf8⟩,
  ⟨1281367849,17079,2,0xf09990a600000010432290a⟩,
  ⟨1281462559,17079,4,0x2fd990a08000000f9e037b60000002d3a8b2e8000000be600c27⟩,
  ⟨1281522619,17078,5,0xd72e356900020977b88c18c00000091622f8d000003128a041e4000000d06a0ead⟩,
  ⟨1281552649,17078,6,0x42e88a96400000574ac262a000008c1080835c0000007f681ba0000002a35c85044000000c56002a0⟩,
  ⟨1281132229,17079,7,0x8130319800000029780c13c0000010b282f90000000e16c8879c000000b26020b8000000f63b07be00000062068127d⟩,
  ⟨1281162259,17079,3,0xa164358f00000024e98d2e80000015e7003c0⟩,
  ⟨1281192289,17079,3,0x2d9ee2e1800000042fa0921400000083601703⟩,
  ⟨1281282379,17079,3,0x117e62de60000004a790a6d000000089261db8⟩,
  ⟨1281372469,17079,5,0x90303034000000294b0ae8c000002c326243e0000002a8b8484c000000f924050f⟩,
  ⟨1281404809,17079,8,0x48281026800000134643fa700000022780d79800000360a22f0500000023488b20000000096222a5200000053d903458000001516c0018⟩,
  ⟨1281434839,17079,4,0x6bca8f94c00000091622e710000013dc8063fc000000a1280d33⟩,
  ⟨1281524929,17078,4,0x47a98f730000000f1a837780000006639091d8000000e26a0e33⟩,
  ⟨1281554959,17078,8,0x22290ec3c000039fb602f8f0001edbe0a04fa00000009520134f00000059498393400000099e20c980000007a3881220000001472e011b⟩,
  ⟨1281074479,17079,8,0x1fea0dde8000001912632030000003ab8070f8000008d9e01343000000537a036b400000099a204f40000002ae980fb0000007822c0222⟩,
  ⟨1281164569,17079,2,0x323b093880000007fa222f3⟩,
  ⟨1281254659,17079,2,0x4fba89dd40000014ae225f7⟩,
  ⟨1281344749,17079,4,0x7485c908440000010a2838aa000000690c84798000000a2ee020c⟩
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem checked0_552 : CheckedRows 10000000000 510510 1281054614 9999999999 xs0 rows0_552 :=
  checkedRows_sound (w := 17079) xpos0 rule0 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def all0 : List Row := rows0_0 ++ rows0_24 ++ rows0_48 ++ rows0_72 ++ rows0_96 ++ rows0_120 ++ rows0_144 ++ rows0_168 ++ rows0_192 ++ rows0_216 ++ rows0_240 ++ rows0_264 ++ rows0_288 ++ rows0_312 ++ rows0_336 ++ rows0_360 ++ rows0_384 ++ rows0_408 ++ rows0_432 ++ rows0_456 ++ rows0_480 ++ rows0_504 ++ rows0_528 ++ rows0_552
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cat0 : ∀ m, 1281054614 ≤ m → m ≤ 9999999999 → CatGap xs0 m := by
  apply catGap_width (d := 10) (by decide) (by decide) (by decide)
  apply bin_sound (M := 510510) (ps := [2, 3, 5, 7, 11, 13, 17]) (rows := all0)
    (by decide) (by decide +kernel) xpos0 (by decide +kernel) (by decide +kernel)
  exact (checkedRows_append (checkedRows_append (checkedRows_append (checkedRows_append (checkedRows_append (checkedRows_append (checkedRows_append (checkedRows_append (checkedRows_append (checkedRows_append (checkedRows_append (checkedRows_append (checkedRows_append (checkedRows_append (checkedRows_append (checkedRows_append (checkedRows_append (checkedRows_append (checkedRows_append (checkedRows_append (checkedRows_append (checkedRows_append (checkedRows_append checked0_0 checked0_24) checked0_48) checked0_72) checked0_96) checked0_120) checked0_144) checked0_168) checked0_192) checked0_216) checked0_240) checked0_264) checked0_288) checked0_312) checked0_336) checked0_360) checked0_384) checked0_408) checked0_432) checked0_456) checked0_480) checked0_504) checked0_528) checked0_552)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def xs1 : List ℕ := [1, 3, 7, 73, 433, 607, 13381, 37279, 4800307, 1281054613]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem xpos1 : ∀ x ∈ xs1, 0 < x := by simp [xs1]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def rs1 : List (ℕ × ℕ) := [(19,18),(23,12),(29,24),(31,16),(37,30),(41,13),(43,40),(47,35),(53,19),(59,52),(61,1),(67,29),(71,32),(73,7),(79,33),(83,18),(89,15),(97,96),(101,92),(103,27),(107,33),(109,45),(113,80),(127,55),(131,44),(137,20),(139,15),(149,29),(151,115),(157,125),(163,27),(167,37),(173,133),(179,90),(181,179),(191,81),(193,139),(197,19),(199,69),(211,117),(223,177),(227,192),(229,156),(233,100),(239,40),(241,77),(251,115),(257,188),(263,39),(269,150),(271,5),(277,276),(281,130),(283,90),(293,31),(307,99),(311,178),(313,179),(317,197),(331,236),(337,322),(347,328),(349,281),(353,152),(359,30),(367,113),(373,326),(379,126),(383,66),(389,326),(397,62),(401,336),(409,215),(419,212),(421,390),(431,136),(433,289),(439,28),(443,415),(449,299),(457,379),(461,131),(463,269),(467,201),(479,327),(487,338),(491,457),(499,121),(503,388),(509,479),(521,454),(523,329),(541,343),(547,461),(557,200),(563,361),(569,107),(571,460),(577,312),(587,75),(593,160),(599,159),(601,426),(607,132),(613,443),(617,59),(619,15),(631,285),(641,255),(643,221),(647,24),(653,24),(659,518),(661,94),(673,213),(677,664),(683,42),(691,517),(701,104),(709,260),(719,36),(727,247),(733,718),(739,420),(743,140),(751,402),(757,70),(761,522),(769,399),(773,171),(787,759),(797,291),(809,261),(811,755),(821,27),(823,372),(827,257),(829,253),(839,78),(853,203),(857,507),(859,641),(863,588),(877,539),(881,433),(883,448),(887,342),(907,90),(911,544),(919,585),(929,19),(937,804),(941,484),(947,123),(953,630),(967,630),(971,144),(977,604),(983,676),(991,950),(997,932)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem rule1 : (rs1).all (ruleOK 100000000000 510510 10000000000) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def rows1_0 : List Row := [
  ⟨10000470631,104480,34,0x2bb9e06ac000000bf635f930000003a5c54b34000001a7b15142000000203b53c64000000b667452e00019d1a48503240000013c6138b000000065ca4ce400000014eab3103000000bbbcc837c0000011ba51f300000004d48c6678000000aae1159200000030b841990000000a2aef1110000003088389c0000000e96add5400021431cbb5d40000000b322c7210000034cb8304980000018ee8ba4300000882092c80c00000107e0a2f2000000fbaca4d50000001b1a48fd700000032481fc440000007ea269d40000003699162d000076f74a838440000004a1809f2c0000022de4229d00000160b987a54000004462605be⟩,
  ⟨10000020181,104481,26,0x2228e516400000342e7876e00000024e8ded58000000836d7a600000004619d7c480000097e215e2e00000030f8575180000007ea74c7b00000035c8d0918000000fd6f414d00000022784fa4400049083a139d10000003ab84aa0c000000aae128bc00000023493e95c000002cdb2dc7100000058da315fc0000016062b42c0000002caa235b80000015e6464f4000000212a959c8000000d0a4521900000020d990e34000000d7683d1500000028b8884440012cf72a4139a⟩,
  ⟨10000050211,104481,31,0x100a171340000002669596cc00000108215eb40000002e49574ac0000014fe1578800000022a9d58600000009c232f7b000000aeb8457fc00000124a107710000004d18c0a40000000f86af015000000251836a080000037eecd72900000032a9b593c000001606eb29d00000020c9a8088000001b92c8c1200000077caa065c000000a5ea810d00000051889a14400000193a25e9d0000003239968b8000000b5a85a1f00000028da146200000067e244295000000497b0a4f0000000cb6222c1000004fc8b06f54000000a2a61a3d000000411805724000000baa20d57⟩,
  ⟨10000080241,104481,21,0x9aab965d00000052b9d0070000008a22f2bb4000000326a46ad4000000f1a912b30000019d1843ec000045f5b610e5d0000004b8a3ebc80000008864f76a0000002c78ba4e0000000d42ce6b0000000696bb6e3800000123a0bfb600000030f92e660000000c9a2a73c000278e3a8a822c00000162a44d810000f4a82a0f7f0000000c5623673000000588a09a28000000de2c0ecb⟩,
  ⟨10000200361,104480,33,0xfd6d96070000002bb8e263800074ebe2f89890000003158df280000000d9a177870000006e6a5cbfc000000aba76c50000000275a59ad8000002a5735bb00000003b69d2848000000c9a143630000004cda4ed7c00000130ad233500000021384487000000733710c20000000212b3eb880000007f64e9510000003bc837f4c000000aa20df770000002818367bc0000008baad83800000071aab1e640000008d2cb5320000005ab82d280000000cab095d4000000456ca44100000008c668a2d000001c8ec20a6c000000a5e67ecb0000002aec1b93c000000d72a667a0000002f38974f80000012d644d7a⟩,
  ⟨10000230391,104480,32,0x3a28e5510000000926784ca0000004f7bdd460000000bf695b960000002498d35a400000131333bed0000002128cd44000000125e526f700000047cbc86f80000013fa114fb0000003bc9c5390000000812708df00000054cb3dd8c000000df6af0e500015f7a6ab7d800000014de2d99100000027fa33868000000d460cb940000002819b174c00000094629dd7000289f288a6de000000120a29ae2000000362893480000000b3e44ad300015d9aab8d678000000b272229400000024ea85f6000000098e80dd60000006f28023e40000010bb0063f00000030880163400000080f0032e⟩,
  ⟨10000320481,104480,28,0x207b5fc9c00036747a166e10000010a0cd8b74000003593356a20000009839ce36c00000093a92a9b0000009ae9c797c0000016066fede000000bf4abb9a40000039e68eb9b00000045283a150000471b4f2e2c30000002aeb35b140000009522bd0f000000530923d5c00000089ee8749000000317a9fb000000013fae7d880000003e481e754000000902679920000003c5c1d29c000001532a5f6500000023488f60c000002cdea3162000171893c8901800000557621cc70000003628058a000000097a4022f⟩,
  ⟨10000350511,104480,39,0x2d6ab77df0001201a0adc2f400000097ad60f300000036fc55f3400000165314e930000005fd95287c00000129334715000000254acfbec0000009aa3339f00000032a9485a000000124a9174e000001659c456b0000001082b10390000004a4ac389000000e4cef05f50000007359bf8340000047bacde9b000000293836dcc0000031ae0d3700000002dfa332200000012932c517000000249a2c98c000000b7eaae6f0000009a7b277dc000000cf2c9ab2000001964ba44fc0000023f628a2900000045fa210c0000000e9647de1000000224a1ef28000001346274d800000026699d230000000aa2662dd000000fa8813b400000011364464e0000002ea90e7f000000081282a7100000046db07674000000c0ec1aa1⟩,
  ⟨10000412881,104480,30,0x285ce15c000000210f3628e0000006d18d44f80000009aaf4b94000000483c51b540000008c6745ee000000f1ea4ba340000016aed2ac70000002849c36380000008924fbf1000000204aba2ac000000baa6daa50000002f99366bc0000011deacf11000000414ab09a8000000c1a0c01c00000027fba7a6c000000da6284ad000000560a20ab00000011ba07ea90000003da81f2e800000238a269ba0000002ea9196d800000080ea588100000031191504000000160604a870000002458904d8000000c8ec1c0d000000260a86f1400000084ea189a⟩,
  ⟨10000442911,104480,30,0x456b624e80000010e2d655d00000020d85731400073a5ee34b4a00000020c850d40000000bb6342ca000000303c4e81c000001b023370c00087cf3684b2b00000026f67102000000037bb3dae000000152e6efe200000048eab7fb40000009c28d58600000055a8b37bc0004d69562bd6a0000002348af510000000bb64b62b0000002678ac180000000c92a852f000000648a9cef8000000d7644abd0000005a3810d1c000445a6e240800000002eab8b22c0000011b6023dc000000324c05a6400000080e215740000004349839a8000000a1260afc⟩,
  ⟨10000472941,104480,26,0x3209e587c000001772f8cfe000000b4f9d9b980000010b2163a100000036c8d58d0000000a2ab2f010000002248cb798000000df7125330000004f58c6f8c00000354e508a90000008d5b3a91c000000b320e64c0000005738363100000017c2ecd370000004ac831d8c000000bce8c6e700011f9c78abd840000014ce8af32000000251baa63c00060a78b0a7580000025acba6f5c000000a52072d5000000263b8dedc000001256a18d300000085d8848e0000003ae220fc7⟩,
  ⟨10000082551,104481,34,0x25e965380000000e8a788090023b6ea2961ef000004b10a987710000003208615080003ef5f6d77b5000000266c5b3f000000b0da156ae000000581cd386c000000963132f60000010fab4cb7c000d45b9e52ea600000037ea47d880000008d20fd9f0000003aa8be5bc0000122a28f1250000002319b55b4000000d5accefc000000258c2861c000003166a97bb0000002939a0f34000001d3607e5e000000297a1f7bc0000011ba86e4d00000020489842000000101e45ad200000022ab94ce80000008c623de8000000e15a8ecf4000000df6e1aeb00021e17e9047e4000001bff2117f000000350a81fbc000d85f4e806be⟩,
  ⟨10000112581,104481,34,0xf8dbe3c4400000129e17e05000001937b5dd7c000001046574b80000002139d9380000000c1a3445a000000234b4e468000000bce738090002550f29c5b540000016ca6f7700000005c693d88c0000011964ef460000002229ba6a000000138f2e5e00000002a89b60d8000000812ed6ab00000041482c55c00047515aeb12c0000004fa92c3f8000000fee2a33300000022ea26dc00000008aa27e3200000061789b4740000011d285fe20001228caa16e2000000107ea56ca000000852914ffc0000018da840bb00000103b98fc8800000286623ddb00000054098b4b00000009fe42c440000002f3a08ee400000124600c89⟩,
  ⟨10000202671,104480,22,0x293b63c00000000df6b7cda0000029369dc290000000deeb64dc00012b90a9d2c0400013963ab1f830000002d6840178000000cb62f8cc0000002d9ab8a28000000f9e29b6500000033cb22c1c000004ea7284e800014c471c9e640000000bcf06d4000000037d919fa000000085a867890000004298970300000114be436f2000000249c8d2700000008ab22c2900000037e98917000000259ae1305⟩,
  ⟨10000232701,104480,34,0x275a64a1c000000df618acd00000055ea5fa30000001427379940000004d195ba18000000f6ad6d3800009a06abdadf0000000d3a1649c0000003418cba2800000088670da800000024eb3e760000000a36af5cb0000002219bd0580000008860e4b0000001544938e00000000832ed73100000165993346c000000b4e0c63d00015beee8314480000016530b331000000578ba72580000015da89c4200000038992609800000102a8888b0b6fa6921b9f7cc0000007fa46cf1000000baec97294000000c9244975000000630b0dd64000000a16830a6000000419a077280f99f2c96e191f0000003ce802b4c00000125e20573⟩,
  ⟨10000352821,104480,29,0xdf6b964f0000004b88e51300000008fe18a4200000041f8dabe8000001972960950000005a89d35f8000000bce131b4000000545c4a150000000c8e1257f0679be8c4b43804000001f2a4ffde00000021fb3edcc0000010660f7320000008079bb8900000044420e8e80000005729b471c0000007eb2bcce0000003f69ad2b4000000abaeae0400000033c826574000000d426959f0000003cf8a48800000010a2859a100000036681490c000000dee250040000003cfc933140000011860469200000039380d144000000e6e418c9⟩,
  ⟨10000475251,104480,34,0x396293f69e2160000003fe736ec3000000384c5a2e8000000812350f700000028584d6b8000000ee6f211f00000045e8c695c00000115acf36c00000022493a8cc00000179e0e80e00000023f9b7d540000015828d5bc000000308931e7400068375e6c25300000053aaae3e0000000b3e0add500000087eb284440000016cb093d000000036c8212740000015ca083c90000002a8b9dbf4000000d3a27451000004f50c14ac000000083604d320000005ab992e9c0000017c2c4b850000002d9c129f0000000c2e83e0300000054fc0debc00000225a2378f00000804bc87e8800000225b21889000000b87805e2c0000017d320fd5⟩,
  ⟨10000505281,104480,30,0x5eec645880000011b7381c4000001f1485d93c00000087e16c34000000560a52d940007bf2867495e00000035c852270000001292b42880000002cf8d04c80000048d6537a10000003f69cd9480000013b290f460000019c18c1fec00000117a0f1a40000005498bc26c000001d0e0e58c0000011d6a38410000000a530df560000002abcb238c000001c96ab5b30000002ae82b630000000a0609b4600000058daa56b00000012562704d000000356899bd0000000a362538d00000025190b0100000012aa41b5c0001a4b9f88498400000080e409cd⟩,
  ⟨10000084861,104481,29,0x8feb7a1700000023485bd780000010433597c000000231ad6414000000e9e34e5f000001c6ec534f400033da62344090000003328cf450000000b3e53d040000009c89463300000012be4e1a7000000320835380000001fde6c87c0000002d5bb2094000000dee0c040000000351bae1a8000000ea24b6c3000005a33b2c1340000014f72abbd000000428925cdc000000a4ea868e0000005b7b2022000000564f27de8000000495b9d44c000000f9e47501000168ba2a97cb0000001a7a44dd000000101398e2f00000d239e20925⟩,
  ⟨10000114891,104481,31,0x7ea194ec0000002458e2de400000124a584d100000025eb5b100000000fee9691c0000002f9bd8e080000014427595c00000065dc5062000000080eb4117000002586ccf0a4000000c4673666000000885ac7f88000000c9b31a29000000263846374000000d46303e700000022a9409cc000000fee4f6c30000004119bc6ec000000b7eeed4200000544bc32c300000016f62c1db000000393b2d2700000008d28a0750000002608191f400000124645585000000792a92ba4000001b0a232870000004a190c4e4000000dee01c5f0001510d68040140000e93ce4065e⟩,
  ⟨10000235011,104480,29,0x84a7700b000000f509d7e6400000119655f46000000311b54970000000f1a146380000002248cf6bc0000013d612a5b00000040a9ca6c00000014f710a2e0000004b8b3844c0000014720dd8d00000038f8339c8000701b4eacb6c0000002229b0e0000000d2160b92f0000008b4b2bdec0000009fa2a6e0000000857b28b9c0000021fa6a22b00000030b9a7a3c000002c3649b31000000c0eca5de4000000886272a800000037e9967d400000ba7a2590d00000056ca14c0000000264e649a10000008c698e238000000c2e232f5⟩,
  ⟨10000295071,104480,23,0x2942f914600000040a8638280000008aa38c40000000281ae1a7c0000090d6b844e000000285b5d6e4000000f76549a300000052b94dc7c00000081e124ba0000004779490180000014f6115aa00011c1718c0ba40000014720d220000000342933fe40000015ca2b677000259b6caab97c0000011c2ca34900000026391abd0000000eda25f990000005318931880000010ba041780000003f58061b0000002a7ac12a0⟩,
  ⟨10000325101,104480,35,0x1a3e18adb00000025e95925c000000aca94a4400000030fad03e0000000aa2337290000001fe8cd37c000000a22d0d340000003899c2f78000000e6e0fe9d000000689cbee90000000c928f73700000073a8bb6bc0000084c2cd5940001381988310a4000000df6cb05800000026692be8c000002c3209f7d0000007d39248e4000000cca890d80000025a1ca3d640000012bf2899900000028b99f2a00000012aa47b6d000002d7e91d7000000011bb07300000000221919be80002d5067263be0000002e4a179a0000000def04c9000000065cc1016000000124aa3c5700000020d98daec000000b3e41c06000000260b06d8800000097a015af⟩,
  ⟨10000355131,104480,41,0xdeef94ef0000001fd962ac800000113eb8a5c0000003c68615280000049eb37fcb00017a24285cb840000011def72830000004a49dc2e8000001d1eb6ae40000003e68d56b800000339ef4aa400000044da4e3a800000168e30b3800000024083c07000000162a0e6160000007b5938bd400000668e4cfb70000002cca331a400000088acc4200000002c79b08a80000047baab1070000004a6a29d4c0000009168843900000022ac1ebe8000000a5286f120000002e8916ab0000000f3a055940000011ea91407c000005c3e846990000002229918b40000011364429b0000002b2b0f6d8000001a3e4393c00000028888c27000000113f229210002ce49a988e3c000000aaf01d81000000497a07508000001312418c400000033c802ba000000081e80276⟩
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem checked1_0 : CheckedRows 100000000000 510510 10000000000 63338216280 xs1 rows1_0 :=
  checkedRows_sound (w := 104481) xpos1 rule1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def rows1_24 : List Row := [
  ⟨10000389781,104480,31,0x89238a1e000000369b62034000005d0a582cd000000c24c5d3b4000000c5e773c600000049a9d6fcc00000097a759680000003b9953d80000000de2b4329000000ff5cceee0000004bee13a2400000022eac8734000528fb6910f50000024f2ac12bc000000e260f4c200000022e9bc9d0000000a060e72d000000258937f3000000088a8dd7300001d75ac31dc0000bc1bfe8beb80000009c3b2eeb800000173226e460000003848145ec0007056864505e00000121481133c000000f6a03e2100000020d90ac6c000006196423d700000032490495c00000083620b00⟩,
  ⟨10000509901,104480,29,0x17ee75ed8a9a0000003508623080000044cf37a9d0000007cac5e0f0000000c3e72ce20000003c68cafc40002e7b523270b00000126e8c57cc0000015caaf0ef000764298b37cf8000000e3e4dd7e00000054fb2d5a8000007d7ea9e8800000071d9a551c000320927086390000004d1ba0f580000011860808800000026aa1756c000000a162586b000000249894468000000bb64470500000045eb8f01c000001246823ff00000712190536c0000023420144000000028498445c000000d4260e7e000000ab38027b400000aa56c01a1⟩,
  ⟨10000059451,104481,42,0x3069645e800000472b3885000000069fbdf73c00000365e57bac000000221bda3f40003fae9236253000000356ad81980000010d2f5be5000000323b54c180000013b2d4ac300000073884e518000002eeeb3916000000221a4defc00000098e6f573000000332937588000000b560d7280000006878b43840000010b2acff600000030b83100c0000022decbfe100000020dc2e9c8000000bab2b62800000053d8a4a6c000000e9728c5b000000530aa18700000066bee82480000003c682015000004c8fa8737b0000002ca8986f400000300f260670000004c2a95d3c0000008d224d0a00000025490ede400000201e43b75000000308a8dd0c00000257f2297b00000049598a51400000478a4276a0000b403f883280000000f3a20960000000320b024e8000000f3e6036a⟩,
  ⟨10000089481,104481,23,0x15173969100000090e8618f400000084e379c300000083dadab88000000a3614c520000004a185255c0013f2ac613eea0000002d39caf1c000000be6b1e5800000028dcc6da800000123a700cb0000004568bf144000001c4e0e2f8000000429a29870000003352c9ab500000047092475800000171228a1800000084ea944a400000090204051000001620c0edc80002df1d2433eb000000d58983990000011db6e0d66⟩,
  ⟨10000119511,104481,24,0x6c0a65ca40000008c69826a0000004af8dfeb0000000b3eb79d200000062f94a978109d7183f329b007f2aad38b44fc8000000abab13220000031b39bf36c000001b9a6fad500000037e9a945c00000224e6a1830000003c59a7fe000000289b09ef80000003fb9a00400000014f70616700012fcf681853000513b536a4ec80002c81b59116800000008ab23d5000000049280c838000000946c171c0000021c5c059780000007e240cf1⟩,
  ⟨10000239631,104480,30,0x3939e5354000000aee58c3c00000020dae0c6c0000032b6579de00000028d8de6a4000000e6f3730a00000030b8dc29800000135a73e66000000378949ffc000000aaed2782000000222948ff000000268a70826000155dc28befec000008d9f2ed840000003238374b800000350eed0270000003c6833f54000000fb64c8c30000002518b0e000000063ee4b5950000001f8b26530000001337296ad00000028d9a44fc00000080ee729900000055ea1858000000165ac52a40000003a2a930bc00000abfb0453f00000037ea09e4400000147201038⟩,
  ⟨10000269661,104480,21,0x4dea386f6000000285b5d658000000a2a571b900000058ab500a8000000b02739ab000000207c492e400000084e1180700000059f9bfed000000384eef5da0000001fa93c78800000159eaea0f0000003b99b543c00059ee524cb1f00000037d8aaa8400000100a07b480000001fab1a4e4000000f3b2462e000002fbb88f45800000081e6358f0009462098032ac000003c9e0039b⟩,
  ⟨10000359751,104480,30,0x34e8e3a04000000e3f15f0b00000045f852380000001652743d6000000303ad0a50000000c1b12a8f000000294b49d5c000009ecef1b510000003849c6400000001c76918c8000000240ac43f000000098e10d6200000049a9405e4000000b4f2efe70000006908b1b94000000aa28baac00000024eb2ad00000000b3eca621000000fc28a7924000000c5e487cb00000058a81f82400000123a67705000000d3599ca2c004d1a1fe470e800000028199c00c0000011d306ddb000003197a9b1a00000014ce4637f0000f459c9918cc0000008bb21d32⟩,
  ⟨10000399021,104480,37,0x8bab7ee400000021285e92800000096276a4c0000003f58594e8000001a7a342a0000000306c4ffe000054c512d37d30000002eda4c1ec0000009827250e00000045e94921c00000214691895000000293943f24000000fd670bf000000056ccc1d4c0000018b64e6930000002c9ab53340000077ea6ce1c000001d15a2fbe8000004a628b9a1000000452cae00000000120f0b5f200000032daac1a8000000f1a09f6200011fc48ca6a38000000d7228bf0000000284b218d00000011ea4860d000000207b1fb58000002f7ea751d000000393a193100000013d6262010000003c5b14fc0000001646a4f9200000028a90f79c00000093ac3a0c000000d53a8c8680000014fe82224⟩,
  ⟨10000429051,104480,30,0x1f71f6b65d2000000234ab93f00000004fb8dc198000000c9a3606800000026acd1c38000347156144310000003a58cdd3c000000eda1311800000027fb47cec0000010ba91cf80000002eabc69740005ab746b18d00000003c59c3590000001ffab01ed0000004fb836b580000008baad2ed0000004659b392c00000153e8cce10000003e9aa8b8c000000c8289209000000254824804000002632c8c5900000074a89d33000000094646bbc000000492c17f0800000088a05b0700000053ab9644000000105322e9700000035cb88f1c000001516014d6⟩,
  ⟨10000038661,104481,43,0xbaa393fb000000324963cf0000630956376e80000005aeadd95400000200677500000000594a5b084000000e8ad6200000003263853efc0000011d234f85000000324c52c00000000db333d0e0000002c7ace5ec00000252e1348900000024594c5640000036d652b160000004979c7f080000011de11ec60000006128c2ac800000336a2f90d0000002caabe2b80000012be8de73000000641a35f100000009fa4d5fc000000294cb2ed0000001a062bb4f0000003ce82e4f8000000aeecb08b000000393a259a800000101f291d00000004d6b2374c00000083707d8d0000004a7897b50000000bf6e5d0e00000494181557800000159e24c4a000002892c123780000007f6440f30000002f3a0c374000000c8e630da000000249987e8400060a78aa0f57000000852c01d20000001a26606bc⟩,
  ⟨10000098721,104481,29,0x17f7194bb0000002edce4b3800000123a78a3c00009d928a5e5f8000000b6675fd90000006e69d6e80000000de274ad900000028ba51d48000001582b44e8000000266a4f65000045d1aa928de000000267ac6c10000000be6d1751000000768ac519c0000009d64e0b70000003f692ff60000001c772af8a000000204aa02c000000167e274490000002bba9a5a40000015b245b0f0000002f38953000000011d2450d10000004c79141280002a71624196f00000020c9840c800000131e40d61000000224802af4000000a2260379⟩,
  ⟨10000128751,104481,27,0x14c6198080000009389e34f80000024bed8225000000524cdf3f400000143eb62b6000000240c52fd40004ca0b6b47100000012cfc50f7c000000f1713ff900000033284a350000002e82522240000002d684808c001725d062f33b000000420cb74a0000000dbe2d7070000002128b46740000012b2ac3230000005a3c27824000001336297e00000002858a0f040000010d2a7f43000043b5691daf0000001532c656b000002540a0f310000000a2ee3bb3000000288b8c4c0000000b1f20ec0⟩,
  ⟨10000158781,104480,16,0x78badd79c0000013d632e330001125d88c2a0000000adfecf33200000027f83964c0005f04460e541000000245cb7d5c00000123aaa9350000004aca2057000000125e075900000003fba95b58000000b9f2547c000004395a12ec000000084b23ccd000000470b0de4c0000009c2a1150⟩,
  ⟨10000278901,104480,40,0x37dadf690000000aeef6140000000329ad7c5400000203e7525f000000332853e4800000119674e0d0000005bd94a7ac00000099ed26020000007b5c473a8000000a0611863000000288ac5d18000000caa10a13000000474ac19dc000000d5a505d500000030fcbd598000000df6ceb1800000056093691c00000099a8d6380000002608318ac00015a4ea2c3fb000000315c2f594000000f762bcf800000023fa2ec280000012b24b8cb0000005fdb2133c000000886c7fb300000031e91ed380000016ba073b40000003bca992d00000013d6641ee000000ce390fbb8000000d7623aec0000004b580dd200000008332372700000023188d5e000000124642fa600000071aa8976c00000081201302000000267983d940000007ea40947⟩,
  ⟨10000308931,104480,31,0x2ec618679000000251a60024000000f86375a90001503e7ad5c9c0000014feb56dd00000027ecd2b10000001cb234a8a00000079295147000000081e7411d0000002d98cec60000001336330ff000000d26b442e000000153ed0a7b0000002588b9bb40000009d6cd2cf00000037dcb2f100000011f20b72a0000001fdb2cc7c000002692eaef900000026a925f000000015522904f0000002cfaa11cc000000baa464c3000000e8db191c8000000e8a6622900000028bc93794000000f1b246170000003ed98e28c0000010ba437a20000004f58884fc000000e960031c⟩,
  ⟨10000438291,104480,23,0xc8eb7837000000249a5458c000000b2673f5e0000003299cebcc000000d8a9331b0000006e4c43bac000000a5eaf1d80000003088b3a940000016520b2e80000001fd825730000000b562914600000051eba065c0000014fe878880000003cea9d6d4000000be626b190000003f0913d7000001b9aa03cdb0000002b2b8c0a40000015e722ddc0000008d2c0a0b800000105281f0b0001e50afc04a60000000d068004d⟩,
  ⟨10000468321,104480,25,0x902f8f68000000da7ae348c000000e8a78cb40000002cf8e0474000000c46580ca00000020ca5e5280000010a3176cb00000029795956c000000b331380c000000b6d94c718000010e8ef2e82000000315c409e0000000fda8f3630000005a3b2c5400000011eaea7a00000007dd8a9414000004342c8dc90000004afc20d20000000eaa27dfb00000059181b2bc00000150a46061000000ff590df5800000099e21ce0000000323a8337800000081e604b5⟩,
  ⟨10000077931,104481,25,0xaee96a0900000043484dc6000000113eb35b60000003c69499c400000102a90e930000002278bd030000000c82ce02e00000032082feb800000124aabbb400000057392e9a00000015020b925000000fcea2a89c000000d422a41100000e66d925fdc000004bc328fe9000000263c2009400000084a478160000008c6a1dde4000000cca6702e0000002f391b338000000a36660f7000001dfab0fec80000007ea035440000006bcc06d44000000ca641a64⟩,
  ⟨10000137991,104480,27,0xda738fb000000058acdc194000004b2e73b350000003fbace9dc000000e4e331c9000000378acbe00000000ba212b3a0002a60ed84914800000100ad20880000003f0ac7b000000009aa91c74000000885ac56d000000113e113fc0000002ae8c2828000002716cea100001e41af932acc000000812ab88f0000007f78a524400000210ea8c0900000075b8a2d90000000c46683ef00000041989f92800000080ea772d000000240b13854000001cfb24701000000a9e98bf20000000dbf22e39⟩,
  ⟨10000168021,104480,40,0x3cf965bd00004a70023922300000069595f0a0000000b92578c20001395d28dcd34000000caad69fa000002e89cda204000000a36767720000004fe9574d800000084b1589c0000004928d4e5c000000be613f89000000893bcf25c00000135a136800000003c6849b48000000952b1b890000003f58c46c40000013362fd1a000000510a35a4800000093a2cd430000001fa9b2f1c0000009fe0c6da0001b5714baf0100000007eb0b04f0000002cc827058000001516694160000002758a3590000be119268a2b0000005919a1f28000000ca647b1d0000003bcb9bb900000020e68566e0000002e5a1588c0000018be6480d0000007a1c85eb8000000de221218000006f89b83f00000000cca60b5f00000024e902744000001b6f000c3⟩,
  ⟨10000198051,104480,35,0xc9ab97d80000f12c88e4db4000000a1238cbe000001946be26f000000153317a6b000000263a5a14000000088ad42e600000044f94f9f0000002193138660000004f7b4db0c000000b02d2e0200000030bcc9a3c000000c7b116250000002408451f4000002686700c400000084283de68000005c3f2e0120000006f9bb4440000002e1eccee70000002588ae964000000c0f2b52d000000216920130000000fd607e1100000031e99dc70000000fb626be4000000f128991c4000000e6e85322000000ac1a8a384000001a022209b000098dff907a8c000000bb6619550000003b998447c000000982a10ee0000001f8883a8400060db620007e⟩,
  ⟨10000318171,104480,28,0x1fd9e082000000124677a580000014eb95c1a400000102a76ece000000ff58d5ab800000151633c7d00000028bc4e1c0000000b3e72ab000000026a8483cc00000085a31d040000004119c5e040000007f66fead0000003fbcbec940000007f72e84d000000639cb9c14000000dfa4d924000000329834234000000d9a2baea00000079892e68800000120e292e50000002df9a082c00000089327bda000000c7599ccd000000165a44e93000000c3e8111b400043f32243c9d00068de6698d984000008c0260cc8⟩,
  ⟨10000348201,104480,25,0xba2582cf000000717adbfd4000001a1e76ed000000023fad759c000001066354ea0000007d0a47a84000000aba71df30000005458bfed80000008aa0fef80000002df93e0900000030ee6cc1000000042caae74c000000a5e4853e0000003e789e828000000aae6689b0001af652b17e4800000186285647000000207894e1c0000008fe03e86000001f07c0f898000000d9a031850000002bba88f4c000000a2a81f4e00000022a8031800000042bf2065c⟩
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem checked1_24 : CheckedRows 100000000000 510510 10000000000 63338216280 xs1 rows1_24 :=
  checkedRows_sound (w := 104481) xpos1 rule1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def rows1_48 : List Row := [
  ⟨10000445431,104480,25,0x3186d6b95d10001836d8b63ab80000095aa581f2000000267adfd18000000cf2d7a3e0000002078d75300000009633513d000000768b54424000000abb343730000002ca9c92000002d58d2d028c000000c3f83ffe0000000aba8ff24000000fdaabc06c00000104e2e51a000000b69bb744c0000018be6d2fb00000047a925958000000e4ec904a00000022ab9ef140000014266332400000076880ab54000000a5221d79000001361a0726400000124a00fa5⟩,
  ⟨10000475461,104480,31,0x9d65854b0000003bcb5cd040000012e2b4fdd000000d91ad03b80000013ee53dd9000009f0694ef4c000001cd6b1feb000005b82ac76ec0006624d7100ff00000020dbc0258000002a7aee5e100000054f9b601c0000009826d18b00000046dab133400000088b2b219000000588ca94e40000011c26a04300000036c8a63540000043d24909b00000023fa23258000001442a8abd00000069ec9fca8000000952865ea000005325a1703c000001082052950000002ca8146100000013b2046680000006eab8d244000000e3f01f420000002138834ec000000916c080b⟩,
  ⟨10000085071,104481,29,0xb54718392000001ea195cf300000027b316c080000005fa9d9cf800000089254b200000002278522b00005e88a2d297f0000005338c5bc400060c716f1318000001649c43f18000004d96efe09000000428cb92e80000007eaae0af000000249cb6f4c0000093bf0c617000000306a2767c000001da248346000000f388a01b0000000a2a871c7000000341916924000000836043bf00027934b80f17c000002386a348700000041088c3f00000292b2020650000002758066440000014fe018f60000003f5c05de4000003093016ff⟩,
  ⟨10000145131,104480,28,0x5318e5d84000000b961971e0000005bda63414000000c92589040000007179dde580000009161578300000034e85531c000000f9b3438b0000003569cd240000000ec310f5f00000055ac40538000000c930ecca00000166d8ba85000000123a0dd5d0000004f5cb57500000019062d14a0000002939ab21c00000114a8ac52000000a268a266c000000b968823d000139f52a17e7c0006bd4be25045000000483a9196400000138e6419d0000004fac0dd0c000b13f8e422fd00000025ea083a8000000b9ea0316⟩,
  ⟨10000175161,104480,29,0x126a984310000011d3bdaf04000004cde9487e00000068084db5800000152612d3400000053a8c723400000135acfb4200000030383c39c000001c3a0e873000022e008b95c400000084a0e1a700000030f834dac00000123a0d21b000000bcd93217000000093a0c40200000031582fa340007a7aca4ace600000027f928dbc0000021fa894d7000001d25ba0a98000000d7307b3c000000267916c3c00000081e25a81000000294a93c280000009aaa4c2400000030b81141800000101ee3b1c0000002ca88a53c00072849280c40⟩,
  ⟨10000205191,104480,38,0x22a9e3570000005d62980be00000032485a5580000016cb1684400000025e959f84000003b0f35fb600000075b8cb0700000041db327fe000000207a48dc8000000b32b1b40000000320bc5890000000a2a6fd130000004e3abf2b800000364a0faa100000049583cff80000013526cd2e0000010ad8306b0000001e9f0a06d0000004b5ba3188000000e9e088e5000000224c2122c00000117e0813000000053d99dc0c000000db246f2d00000069e81bb6400000095224b66000000441c91c4c0000012d6645d400000098cb8edd4000000b4e43b720000002c988d30c0003d8b93030d8000084879c8bf58000003292a2e3f00000065cb07cf00000014eb0184e000000c1d904ec800000087ee1127⟩,
  ⟨10000325311,104480,27,0x1dda9935700000058ab63cc0000000fc253f320000002ed94f2c8000000e2613ada000140e388cb97c0000010a29178f000000213ac571c000001ddab0ea400000021393c4bc0000012926ba7900000082892d6bc000001906ab4500000002c98acea00000007f6aae880002bf0f7ca9cb800000215ea9cbf00000033f9a5054000000892c8d710000003a8b203d400000088666d660000005e5898ad400000c1be24b04000000234b9162c00000088ac420e00000053099018c000000d0a82e51⟩,
  ⟨10000355341,104480,30,0x1cf2be51bc000001b8ed8f470000004b8b60dc4000000be657d000000002638d105000000083212ea5000000a35acb5f4000000b6611aee0000002049c4d78000000b3eaf76d0001ec68fa3d878000a86aae6f16500000020db3b524000be76960dbdb00000022aa36c8c00000081eecbc00000005459b05ac0000021e6aa38b00000037eb21d340000010b2677bc00000022e89998c000000f8606174000158e71897fec000000c5f05bdd000000329c16950000000fa62578f000001701a0c8b40000014c322226000000245903f88000003f2300d31⟩,
  ⟨10000394611,104480,29,0x2feb1830a0d0fb099ebdd30400000135b35e48000000aa1ad1a94000000952536ac000135a4794da00000000d47133410000004aaa4bb400000011c2b13470000002609c35080000008329022100000b8ddac03d0000000a2eee0df000000258ab42540000007f72cf197d046fef7b2fb880000026ce6baaf0000004fb8adadc000000dfa29cad0000003569a6340000000bb668f310000001f8996db4000002e6665b68000000266c91ebc00000266f2345e0000002d6807bec000000b9e219280000003419847d0000000832a0368⟩,
  ⟨10000484701,104480,29,0xe6e9942c0000003da963100000001582181ef0000004f78d9e30000000feed580b0000004d18d40980000011de74c3f0000001fe95065c000000812d3adf00000044d8c68ec000000a5ef08a10000002e5a4178000000143e4edae000000303ab23e8000000f3e2ad3d0000006209a3cd000000087ec8d4a000000297a1ad940000007fa664690000009c5997aa40000008bae5afe000000285894fa000000085a03c9300000142e90e5ec000000b9ee382e0000004f180a074000247c8e41a75000000477904a60000000ec220dd1⟩,
  ⟨10000004221,104481,29,0xb2a18f440000004bbbe25e800000091637efd0000002498dc6c4000002afe170d50000003a89db738000004f8ab4f9500000583ead372000063d072b49790000005cda4fc4c00000b11ab2f8e000000ba0ccac30000000c5e10f4000000053d841a84000000aee0ff5300000022e83e264000001f770effd0000008108b562400000093b0c535000000851ca70a4000000b9329ac900000038fa21e28000000a2207de900000103ec98ae400000102a25bb2000000dacb15b1c000001052253960000002f9b0d7e0000211f16618df⟩,
  ⟨10000124341,104481,27,0x135b17ed600000050fad8da0000000f92f50ac00000065dad29240000016ca136b40000003e68481b40000011363162f000001176bc3fec000001337306c7000001110841448000004cdecf12e000000c428b9dbc000399d82adc70000000828935d6800000513e6c8b2000000b5e8a5394000000d42c84d3000000420b1cb0800000125686f2800000056789a370000000caaa50ec00000030388ca1000000098e82bf60000004118887dc00000083221afd0000002f980219400000115a804d9⟩,
  ⟨10000184401,104480,38,0x3268658940000020f61637700000250ec58bc4000000eae94b25000001008c511b8000007f9a9424a000001008cce5c400000150a1389a0000e1e9d8caf3400000092611b4400000022794685000000786aef4440000002a8939db800000124a0da9b0000003a59369340000013ea4c006000000213bae8600000017bacb856000000bdc82c8d8000000b022ae770000003299a70d000000101f092c2000000351a23da000000094628092000000815b1f1a00000007e2c6b5e0001c3652a198b80000024632604a0000027bd912ad80000008c62442e00000028b8910a4000000b3e03b1c000000245a8c1a800045a1060224f000000560a87c10000000dbec0a420000003c5880b68000000ca62025a⟩,
  ⟨10000214431,104480,30,0x2279e5d9c00000081e78c76000000eb4c5a2300000032f295acd0000002668d5f780000007fa731b100009a06aac6310000001f46f011d00000039b9be3f80000008aa8e8eb000000510bb87f8000000eaece1fa0000b98d0c372940000009264d4ed00000042e93431800000097a2c5db0000003ddbadd8000000089e6a1d00000004a7b24f28000000b4e2877b0000003f592126c0000009ff0696c0000005a8a971f80000f095e657a40000005ab813c18000000a2e243430000001fe90d110000000b6720a1500000028db02258000005882e0782⟩,
  ⟨10000244461,104480,24,0x411960eb400000120a35fc20000004cdbd66ec00000130a7536e0002533d3ad38e4000000aef14cf600000dc17a4e9640000008c6535190000002cfbc9b9c0000007ea1264e000000492cc4598000000baa5016d0000002938ba1040000017128d2f40000002a8aabb6c000002176099d600000138bc2593c000000a52c927e00000042c899be0000000b56266c00000004aca154280000007fa83e1e0000004c2a8f3a400000133640206⟩,
  ⟨10000364581,104480,27,0xbf73917e000000221b627b0000000902180c60000072c9adeaec000000c82b64e80000002d58d35e000000147333e4f00000047cbce4e80000018ee3384800000051ea4aacc0000018173182e0000004a6b436b40000019229035c0000003629b7c8c0000010420dc610000002549b5c2c000002c0e8d5d00000002458b0a580000008aa2b3800000004f19a406800000088a666ad00000035c911dbc000001426a468d00000062dc8fdf8000000bb622e1500000048280b664000000bb6a2c3a⟩,
  ⟨10000396921,104480,29,0x9b8436566610000008d0a5833c00000088634ede00000021f8531e40000049ee94a060000002f3c502b0000001b02939050000006e6a4abdc00000147ad250400000039bac5f0c00000115a9149516ab322a8cc4cf0000000c4690ba00000002cfa40354000000a2e8f8630000001fd8bbb180000021230cffe0000009a28a9170000000d462a1b2000000b72b1ef100000024f2e67030000004f1b90d40000003dc6c35f300000021690ae2c000000c46417270000006bc9040e40000010ba80b3400000039ba81664000002e46204c8⟩,
  ⟨10000006531,104481,20,0x234955e440000007f65519900000020cc52828000000de31380a000000315ccbf9400000094632dfa0000003ab8c94d4000000cb65221900000127ac3e314000000bcecf157000000801a3b6540000009faedef00000002639b0ecc000000cb68af8100000028bca696c000003562295e700000023f992adc000002e824487f00000041f80fcfc000000fc320f0b⟩,
  ⟨10000066591,104481,25,0x9aab980b00000123cae4fdc000000d42b88080000001f895ad50000000bf6968590000003c6958f08000001d62d6009000000608853574000000dbe94bf40000005b7a4eb64000000b1ed31160000004a6cc7540000324fef1153c000000267933e900000020d24c0a60000004fa927f6c000000b6668eee00000026a9213840000035f6084a300000085d99f93800000087e27e460000004c4c9f3ac0000018eee4f64000000393c118e0000002302c403a⟩,
  ⟨10000096621,104481,30,0x258ae5a7c0000008fe396020000005728e489000000171a3902b000000303960b1c00000246e37bf40000009b6bdc348000002f2a74a870000002bbbce5d0000006ec2130ec0000002bba42c6000000100a106c300000031e84157c000001046efb9f00000037b9bc750000000e4e0c322000000332aab7b000000124a0a702000000713924618000024152084660000006feb20cd8000000ef307ebd00000024e89781c000001c9725d10000000d1fa11600000000f8603c9d00000085290dbc8000000ef20365a00000259d887a200000017f6004d7⟩,
  ⟨10000126651,104481,25,0xa1238c640000006b4c5f248000003556b67070000002cfbd12f4000000c9ab42c30000004a7acf6f8000000be6b1e42000000524945a24000000b1e70c5f0001193618c0bc0000000b326e93000000027e93a43c0000021fa8de8f0000003b9c3403800000260e4c34a00000028bb2ca7c00000143e4aa450000011c18a9f10000000aae6a4d40000003c5ba286400000094666ecb0000003a5b9822400000214a64e3800000030380d2c4000000de2a10fe⟩,
  ⟨10000246771,104480,19,0x10b2192110000eca898db6d0000355f0a545570000004d1a4a34c00000126a4f1d3000000260b337d800000104eac0440000002d6a2c870000658a5aaaa1b000000daac28bbc000000edb09e2a0000003abc224ec0000013c60854d00000050fc212e800007448e473b100000028d894c5000000085a2352100000037d98b6d80006cf806a0646⟩,
  ⟨10000276801,104480,17,0x165a7608b000000533b4c7fc000004cca31cea00000036ccbe570000000f922f879000000ddf8a90b400000129ee9daa000000747a27240000003a8208a5500000065ca9efc0000000b0326cdd0000002ea89880c00000164685f1c0000006419166e000000d726e3546000000938a8d37c0000035aa62bec⟩,
  ⟨10000366891,104480,32,0x2eda6349400000272258c01000004149a62f3400000107e1724a0000003ce8db874000001d62b58c00000003fbcd3ff800000120a34dec000000882b4cb6c000000e6e72ccd0000002d58c76580000165a670c3b000000402a42de8000001d620f35d000000c3f93c2340000007ea2e6b8000000414c38520000000aae0c4e700000024eaa99f000033bc3e89fca0000002cfaa762800000080ec97ee00000053399f85c00000104646dec0000017fc81a47c000000db28599d000000579b15990000000c3ec4d7e000000332888eb000000093a420180000e9670c8721c0000013d7207cb⟩
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem checked1_48 : CheckedRows 100000000000 510510 10000000000 63338216280 xs1 rows1_48 :=
  checkedRows_sound (w := 104481) xpos1 rule1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def rows1_72 : List Row := [
  ⟨10000399231,104480,32,0x27ea6130c000000a2eb64b700000033fa589ec0000018ee14d2e000000207a53474000000b5a33b0600000032dc4bfc00000010a651bd100000020c9c4870000000c1aafa16000005ad58ba6440000009164e16a0000004c79a9d84000002146c9755000000a82aa566c000000886c88ad000000240ca14e4000000b9287acd00000027fa1a16c000000f1aa675e0000002638197a00000019e205d680000009479144b4000001c4ee460800020138491011c000003dc643e80000000ce7c0f4f8000009616a3a580000003a7c0bea00000015cf0222e000000495885a00000003b32405c0⟩,
  ⟨10000459291,104480,22,0x9c8a64b30000008c8a36d78000000419b58ce000000099ed5faa0000004ac84634400000d1322dcff0000003b0935b2c000001af24d3ca0000004d6a30ea40000007f66b09c00000030392c1040000012d689e770000002c7c1f204000000c7a876eb000000266894c1000000129323f4700000085888d2b8000000ccb02b5c0000004d688a30c00000089e010df000000542803e80000000832205a5⟩,
  ⟨10000489321,104480,24,0x1806b65578000000d8b17f4500000317484ee8400000774f12b61000000578947e540007621127159700000084e94417000000084e0fa1700000115183d21400000081eaefdb000000491a3b998000005206ae6ca000000b1cb378340000037ae0cf9a0000001fd933898000003292ac9bb0000003f0bacac40000ef4e226a5e000000743c12c64000001646644300000002caa8866800000083221c8b000000510807004000002a5200ac6⟩,
  ⟨10000008841,104481,21,0xbaa192f50000002128634780000012eef78e7000000573a59d480000007e31624b0000002949d6530000000d3a14739000000258a513ec000000a5eb249f00000047aa48ecc00065b696cbbcc0000004028aba100000011c24a7c3000000303a23e9400000287688d1e00000036fa9fe38000000c3e0505400000042fc91df8000000f8643ccf000000c38b0ec68000001a0662b82⟩,
  ⟨10000128961,104481,24,0x26385bcc4000000e2655823000000297cd586400000159e3377200000030bb43cec000725bae0f28700000035c93c648000000e3e6dcf300000055a93272400000097aaaa230000003239a7100000000f16e9bea0000005b7a2545800000084ec7ed300000044d91cf84000000dee672a200000041f813e34000000bf6e4df80000006dea8ff7800089d48e83a650000003a2a8e4e4000000902c2e57000000420a85440000001d6e6039e⟩,
  ⟨10000158991,104480,23,0x135218d630000002df962880000000902186760001bdd799de78c0000008fe14fe800000032d850acc000001cea13a4d0000003a58492f40000014927189f05f912b35bb541c000000e9e2c88100000026acab54c000001312eac8e000000221aaa4dc00000a4c289ed300000055a9a5cfc000000c8e06a1e0000016b8c97488000000b022493400000042cb8e8fc0000035aec147d00000029490339c00000176f00b34⟩,
  ⟨10000249081,104480,30,0x35ca62e50000000eda388a50000006b4adf98800000129e774a50000002f39dad2c00000123a73cd600012623984d1f800000080e91af40000002f38c6a50000000916b09dc0000002d5b40a0000000b2f66f0b800000037e8bc1c400000099e0d6a6000000323c2ec68000000de2ebab40000018e1ba535c000002a6ec8a8900000023fa1f5f8000001d2a06dab0000002e789a8dc0000010d246434000000608a91e24000000836a36400000002cc80984000000113e025a0000000966887c4800000129ac1be60000002e79054580000008ba20fc6⟩,
  ⟨10000279111,104480,32,0x3848638d800000098e98c6700000050f8e206c000a79e2e984e1000000324c59de8000000a4e75e750000002d5ad79bc000005f6715af20000002b2cd63e8000000832154570000015a58540a80000008bad43e20000008108d05e4000000aba1414e0000004388499d8000000892d14790000002ed8412e800001d0966ffad00000023f93dde400000080e2ea6300000035d9b2b080000011ba4c0ff0000002e5c2b90800017bdf22a2c50000002a8927994000001046c878500000214b81ada00000014c224eae000000258c8c7800000014c281659000001640984b640000012e2209e1⟩,
  ⟨10000401541,104480,34,0x4079e4ba8000000b3e17918000002a7e85b494000000e4eb59f00000003cebd3c9000000120a73d3100000044194f26c000000b3312f3e000000da7ccb390000000da731e500000002e49c48000000011b610dd50000002c093fa7c00000120e8f2460000005099bb0dc0000084462e1860000002668b7fe8000001c76adf260000860af9340fc0000012aa8ce280000002cc9b3158000545ba22b3aa000000315aac860000001baa2a0d700000058dc26dd400000081e88fc6000000d1f8a2b640000009d60574000000024e80fc64000000d06c3130000000270884a40000000a36e0f1f00000040a982948000000962a0877⟩,
  ⟨10000011151,104481,21,0xa165729c06637e8d3a5a21000000119635e720000004bba577bc000000df635bb20000009478560d8000000cb65519b000000a9585310c000000f3ad0dcd0000001fe9c35c00000110ce2edf800000033cc3b7c0000002caa2d1ab0001432ce82fa4c0000008860b5dc00000088acad3400002998230a43100000032dca70940000014f62395a00015a58980d884000000cb601058⟩,
  ⟨10000041181,104481,25,0x162a9695c0000002b2c545680000010ba340180000011eebc4d5c00000088630f280000005faa3cd3c0004f80c2ef16f000004c2883623c000003dfacd66000000034ecb53d80000009c22c91800000027f8b1e18000000b020a46c0000006e4a26bd0000004616e90140000005a3922e3c000000c82474c400000037da9c5c4000000962c54c90000003cfc937f4000000b1f048240000003f0911c8c000000df682cb7000000ac7b0a10c00000acba80d10⟩,
  ⟨10000131271,104481,20,0x288c6431800000081ed4f9600000022e9c007c0000013eaafd880000003c68bc0900000010a24caa0000000497c2e51c000000c9a6aa6600008445ea2a3cc00000084aaa7100000009388a975000000087f09506000000356a1c34400000107ea6849000000882b9273000000120e44926000000231a91438000000b9e24273000000221803494000003a9680b48⟩,
  ⟨10000161301,104480,39,0xb32d8e380000002409de414000000d729696b0000004b5b5986400000084a161920000002b2ad6d40000001732b584600000046e95076c00000138e12f8d00000042cc488bc0004a161ad0c900000ec84cac1cd800000080e2e118000000542b37b60000001f76cd7b60000002ed8338e8000000a166ca2e0000005458b218c00000120aac7620000004778ad8fc000000fc26917a00016e7839a380c000000a2a6855c0000002ab91f37400000f272c7bfd00000039b99b274000000902e6c5b0000004fb899c2c000000e8a24d0100013579e893054000000ea2c47850000003e690f390000000bb6837fe0000020f9c0d7b40000009262252e000000aa4906fc000000128720dd8000000441902ec000000081e0072c⟩,
  ⟨10000281421,104480,33,0x6f556a3795300000058d95acc800000196a75fe9000000221ad71c0000001246d53e3000000641cd421800000081f14ba7000000411b517780000010e2f35f000000020c8c94140000011d2315a20000004d6bc25640000012ee8c70d0007c8da1bb1950000003b328ba0c000000266b2cb60000000fd62b0ca0006ea32f9299f40000037068a0930000008d5923cd0000000c9b08f25000000d58b22600000000df6e83ef00000027599e8ac000000b5a0701600000075c89b7880000023dea4b17000000227b8b25000000084a02b76000000275a851d80000009fee0da9000000434a011e0000000c7a001e7⟩,
  ⟨10000341481,104480,27,0x1eb334f1b000000323a50e68000000b6633eda00000035c8cf194000001eb63256e00000044fbc86c8000001726d0b7d0000001f8940e8c000000ca68f136000000509c3a7c80000077362dc73000000270a31ce40000007e26c70a0000004a48b08580000008baab5cf0000005f48a9afc00000152f09d530000004568a6e7c000000eae07e4100000058d89c9f000000277685df1000000530a91a1c000000b96e3ae700000035688d230000000fa6a305300000026098899c00063bc370183d⟩,
  ⟨10000371511,104480,28,0x17a8168604f4000000b269802c0000004a4a5f77000000593ed6a990000d1bad9578bc000000cff35b100000009ae9550580009fa3ae944f900000042ca44378000001f5a30c03000000542bc22f80000014c6508980000002229b9f4c00000084e8d6ce0005c4b1f8b59dc0000011eacd42200000032acb50840000008322c5cf00000032482de3c0000018e628e240000002c0a21a44000000e8a8836400000025eb8de28000000a4f2298300000049a988234000000b3e811430000004749044a800000359e2024f⟩,
  ⟨10000406161,104480,21,0x5c059637d070000003a2a42da000000115a503d40000068ab8391d8000001a7a8dd14000000cedcb29ac000001cba8c7300000002ccaaa4440000010820a0740000002678a7dc800000085a09f30000000531a242880000015e6082de0000003edca027400000120e064910000003e1816538000002456a54d00000002cab143bc000001906a4aba000000b4bb1275000000092620e9e⟩,
  ⟨10000436191,104480,34,0x166edd85e39c000000deeb77c500000040a95c39400000184a7698c0000004afad834c0000008d235e4d0000006958d40a40000009027413d0000004d19cf2a0000000a0613b02000000792a4eba40000012ee9371600000020c846aa000000165251602000000e9f9c28d000000e2668ff890000007a183e60c000000c226f8510000002668bc88c000000de24eede00000062fbb6220000003f5e6c48d00000035d826360000000c46893b90000002cc91ec4c00000099e454db000000311a0f73c000000c5ec26f3000000e1ec0822c000109fa201efa0000ac970c06ce8000000b3e8160b0000043d99851a400022bc5e40a9a⟩,
  ⟨10000045801,104481,22,0x204b646440000021e298b2e0000020bd8ce24c000000bce5290500000022e8c95b40000008aa3074d0000b6badc4154c000000a520fa6d000000324cb6ca40000011ba8d7f4000001914934264000001bfeec2200000003178307e0000000c8e0bebc0000ac5039af23800000085a0ad31000000abeba7a0400000120a692c3000000852a9adb400001323e85a530000020ac9115a00000013d7000ca⟩,
  ⟨10000105861,104481,31,0x159eb91f800000052b9d507c0000013ee14e21000000fbdac8f34000000dee91d34000000303a443c8000000f6a30f400000001fa84362c000000fb6f03d10000003a88406540000007f68fc5800000091b8be49c0000022c6aeee00000006598baf0400000339e6e5fb000000bf0a39618000000a36ad69e0000006f3caf17800000099e0b0180000002248ab30800093ca8e0945500000478e81e2dc000001e1707318000000b07b1be34000000c83069a700000026ac99d2c0000014628672a00014de93c99454000002482260e70000007a9892bbc000000a1301727⟩,
  ⟨10000135891,104480,35,0x1c4238fb6000000747cda91800000157ab68ee000000d11c54d2c000000886336fa0001591bb949aec00000260e11e31000000213847114000003bea719f90000003e1846618000000b3e71381000000537a44834000001f5a4d40f0000003f092efdc000001516eb9540000003418ad4b8000000c0e4ab2f0000003dd927fcc000001d8689d2a00000036c9245e8000000916490db0fce04ad1ba05e8000000a1647eed000000ca889f2e400000203ee6f8d00000025181b97c00000097a46d020000002458941180000014cec48280000003aaa90b7c0000012920321100006b31980bef4000000e26226c1000000251b823640000018ee4063e⟩,
  ⟨10000165921,104480,38,0xab38e513c000001a26977ae000000231bdd714000001426772480000002fdcd8a2c00000080e361dc00000034ead6ecc0000010825379d00000036cccd6e00000013c6934ca0000002938cc7e4000000eaef151c000202721cc5360000c64d67100540000002818bbb90000000f1a2e7e800000020d9b7d340000024beecd5600000027fb2ea900000052222b06b0000002fd921e68000002842880720000003e6b200b4000000d7666cb7000000603b1ace8000001cd60650800000054ba18310000000c22a5b0b00000027f913cfc000000edac4bf7000000362c0e9d400000135a83a300000003a5c8d15400000088622bfe00000020c9885ec000000f1a621150000005318844c80004e0f0ec0f7e⟩,
  ⟨10000286041,104480,32,0x3fb8e0e840000012467826500000020c8dd0c400000293316962000002cd88d9804000000e8a55a5d00000033c8ced0c000000aee537c70000003e194ad40000004c7ef294b0000003668c76940000020d2313a80000002248bd160000001e860e6a90000003aaa36da0000000e8a4c1b400018e33aa2b4d00000011eac9b5a00000040a923c4c000000b03283ad0000002c99a0d18000000d0727ee7000000bcaa1ede8000001736a6fb10000002ab994cd4000000e6ec349a000000acb809d18001a8c9cb0230a00000020d98415800080fd470095d00000020798181c0007e987200534⟩,
  ⟨10000316071,104480,30,0x42e9e5440000000d9a98b3d000000221ce073c00000100a171b30000003a2ad8e24000002d525579c0000003ceb551f400000089215407000000482bcc438000000da632c4d00000041f842eb80000047c60fa930000006ed9b9f38000000836ae66500000037bab99500000008366dc2900000036c82d318000000def096f90002723eb8249400000013c6486cc00000055e896a9c000022b9e04d620000002abb8f41c00000081f0348700000392ac08994000000b5a620e80000003ab80786c000000a06219730002779e9b03980000000bcf20570⟩
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem checked1_72 : CheckedRows 100000000000 510510 10000000000 63338216280 xs1 rows1_72 :=
  checkedRows_sound (w := 104481) xpos1 rule1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def rows1_96 : List Row := [
  ⟨10000410991,104480,21,0x1043397510000004a48df3e00000030aad6d580000002d6a59f4000000164672f320000007b3aca1e000000125e1278d03b38eae0cc44a0000000fb690d3000083c7039bedd400000964a2e8d50000002ca8abfec000000aaec86440000002cfc9d9a8000000b5b042ba00000045fb8c70c00000085a222d9000000240986c300000035f6c0b5a00022b000c02b583e4ed582a8086c⟩,
  ⟨10000441021,104480,23,0x18c336de60001cf6329549f0000000ee63392d00000022494caf8000005efab175400000095ca444b8000003d7650bb5000000203bc188c0000007ea8e7860000002d58341ec0000030e30cfda000131114cb2f180000016530bd0d000000285927df800000080e098b70000002f98a4784000000886675290000002c7c91794000000eae433a800000036290861000000090241b37000001beac85df8000002f4a00ed0⟩,
  ⟨10000020601,104481,22,0x1faa658680000008fe5909f0000005379e38ec000001517183cf00000032da5fa58000000f86d77590000006638db75800000157a9416a00000021f94bba800000129ad2a14000000251ac5e1c000000f92aef7b0000002e58b1ec40000011eacc786000000533b2fc0c0030cf716cade700000028bb29740000000cf2a874f000000213a9b688000002726e3890000000a82b8c1e4000001ba600196⟩,
  ⟨10000050631,104481,28,0x743b61d2c000004023175d100000042c8479d80000012eef1b5700000075bbc45580000008ba309d40009ab2c0a42564000000a170f80600000105ca3adb800000084f2e27e0000001f88388fc00000129b0ded2000000de89336e80000014c28c57c0000002eaa3088c0000011866b56100000049282b0cc0007f1b164a7990000005768a897800000088609aa90004842938a2cb4000001462c7ef10000003bcc1d4200000008fe0739d000000413c90dd0000001e16e34c90000003938851d4000000982a0682⟩,
  ⟨10000170751,104480,33,0x1502d94eb000000320b62d3c000000e6e381b20000006369def3400000135a559400000002d3b4e67000000404eb361c0001a18ab846b7c000000d73303ee000000303cc08f800000120f0ffee000000212b3c10c00000210a2edbf00000028893b438000001966cd5830000003f5834a2800000135a2c6670000014d5aabb2400000099a0a83700000026a8a07140000012ef281ae00000026a919ed40000018be2648e000000213a98e7800000216265b660000002c08930e0000000c0e6413800000026090cbe40000008d2c2ea000000026790772400002737a21a7c000000896905b840000009fe213c3⟩,
  ⟨10000230811,104480,29,0xa12d87cc0000006e49d95d80000007fa55cfa0000003dab5508400000098234926000000342a4cfe4000000b7e52e700000003aa8ca0e8000000e4e11d5b0000004618c4e1c00000176f2f65400000026a83798c0000082b30d9730000003208364840000008930cd760000003429ac328000000f9249f30000000362b23e880000024e6a87c4000000603c217d400000097b07f1a00000058881c3d40000042b6e60480000003e1c974840000014c245c670000001fe88ea30000000eda41cf90000002f3905c90000000ee6a033b⟩,
  ⟨10000260841,104480,23,0x1a42d73230000003a2958ca80000010d23502a000004b50850ff8000000886927ef000000275846e2c00000134631277000015a5383f790000000d428fae30000005abaaf30c000003ae229bf0000000549a235ac000002ad6e73a00000002bb818cb8000000ca644f6b00000027ea126ac000000bb602eb500000054c80b3240003754fa228e10000003fba0935c000000b562213800000114f9865ac00000100a20e5e⟩,
  ⟨10000290871,104480,32,0x555b65adc00000088b1853500000023fadb4cc000021c3a54370000000203aca0380000008aa71db200000040a841930000000d3a0f1aa0000004bb936a68000000c92ad96300000026abb64f800000102aac8d50000002d3b30e4c000c070ae2bc9600000022e8271e8000000c3e49b9600000058dca1ab400039b8be8842e00000098caa0c640000010a7075560001600b281be84000002e46251b600000035db142880000015ca2480f0000005ae891b9c00000102b0420d0000004b5a8e820000000def223e10000001fa9884b8000000a2a4148d0001afcd3a03f1c0000014f6805db⟩,
  ⟨10000413301,104480,21,0xbb698f460000002edc57ae4000001472939e90000005abbccd3c000000a2e319d000000032984509400000084e700190000003569b709c00000099aed02a0000002c79acd40000000cb6e866a000000ed3b1ff7000000241aa7821000000495c937540000012860432200000052bb908f8000000aae6332d000000315b046a8000001ed620f55000000428982c20000001c4e20754⟩,
  ⟨10000443331,104480,36,0x44d9e5bc800000129e396b400000022ebe432800000120e98f6b000003698a551a8000000e9e7530b00015bd5d9d4004000000e8a74ebc00000026ac4e9b800000cbf6d2b1e000000413ac61a80000015e21175e0000002519c3f58000000ba290409000000896a3d90c00020bb6e2f2130000003cfa34a20000000d5a0bdde0000004a4aa81a0000000d0a69d770000004f1aa602c000006656e93dd00000027faa3ea4000000c1b0869500000022ea9e6380000037dee78c60000006feb1b444000000fc2062ce00032c92181676000000241a642c400000020498b80000000114a62a9c00000033ca067ac000000aa221410000000434c039500000015b200090⟩,
  ⟨10000052941,104481,18,0x4418654a0000002f3e98bc40000001facdea340000011ea77515000000630bdadec000000fee5470b0000006ffa5118c0000009c29409b00000054fa3d410000000baa2ece40000005bdb36978000000a364d6860000140099ad8780000020f24b3ec0001a8d618a074c000000d0605a580000009f5b0c8380000013ea02e24⟩,
  ⟨10000113001,104481,26,0x3e68610e0000000ee6b5c300000004528ceb9000000130a739a3000000bdfc4a9e00000012aa3229f0000002048480d800000b2f7119eb0000003bc94515c000001a9e50bf3000000474842840000004b024df1a0001e391d9352d80000131eacc8900000008d2b3203c0000013eecc7f200000047c831b2c000000b1eeb3630000008078a9f740003c45b62a51a00000024eba851c0000009c2894b20000003a589d4dc00000095205abb00000023198fb6800000093a00905⟩,
  ⟨10000143031,104480,27,0x1fde382690003dbd32859bf80000010be3550600000023f8ceb7000077e8eef32ff00000026094bb08000000aee7211600000030b8c7784000000c92d1c980000003509462bc00000101e3170f000000a9483f95c00000107e2fd7f0000009abb3be200000011de8e3d90000004958383300000010466c52a000000465a2f818000000b4e2a8af0000003f0b29a000000036ca88bcb000000251ba083400036c39b0699a000000b54c1756c0000014ea45a96000000549893d4c000000d4284b7a⟩,
  ⟨10000173061,104480,27,0x2ad7195b8000000213be064800000085a97cd20000004aabde01800000098e775f1000000245bd0a0c000000ca6b17c600000053a9c3d84000000a073090a05de70a9ab3d0d80000349ba2f294000000f038b6ec4000000aa22d5f5000000b578b3d24000000a2e8a905000000419829410000000c9307e2400000045e91f1140000025830692100000030f89757c00000277725a3700000027581689000000097b2409c0000002a880d628000000d0661dbf000000213901ca8000001977000f3⟩,
  ⟨10000293181,104480,26,0x1fefe9960c0c00000084a96bc2000000366ad93d80004b5692346bf00000024985194000000097a120180000003da94287400000090210619000000a19cbf4d00000008d2cec1f000000477c3789800000129eacf550000002d98ad2e400000162ae89930000037e5ca00e000000114ae7c9c00000058dc9d2240000013b2473020000001fec1a9e8000000a36062050000002ab916094000000bce248da00000064198fe040005823bee35080000005b290ad9400000135201ae9⟩,
  ⟨10000323211,104480,27,0x982593b50000004918e44a800000087e5882d00000024eadac840000010b23653a00000027585599c000000b26551f40000004d18cc74400000098f11f60000000234ac55200000010820f8c90000002b293821c000000fda6dfea00000048e9b013800037abb24b8bc0000002ca929498000000cfe08c810000002e7a2176c00000083646e150000005409987a40000009460574a000000315a902b4000001bfa62b2100000038498936400000234e0128f00000042fb02e9c000000a12a082c⟩,
  ⟨10000445641,104480,35,0xdee1923d000000eb1be3588000000a5e9717a0000002bb859a18000004f82d3bda00000035084cd4c00000882e1303700000020cb49c48000002fea31b59000000308945f30000484be650dde0000002408c2fd4000000aaef004400000048e9bcc9800000120a6d53d0000002ca93408c0000015526c336000000294bafdd80000008ba09cf300000032d8a5fbc00000173268227000001c7fc9fb1c0000055d68768300000051c99bba4000000ba204f6d000244eb9b080e40003a557e01f63000000311a87b7800000171301e2e0000006f3c83fcc000001f76c099500000032a981d98000000952003ea0000002eaa80374000000c9200022⟩,
  ⟨10000505701,104480,34,0x389ce429c000000eae18d36000000332b62154000000c92980660000004f1c5feec00000135316fc900000038995b608000000fdb14f2700000065a9cea840000011de324e10000004fa941dd8000001582900c9000127a878bce00000000886ae0ef000000224bb78280000013fa6d45f000000678c33fc00000009824b89300000080f9aa110000000c8e48ab600000047aa2294c000000ef2689be0000c83faaa18cc000000caa66ef2000000216b1adc8000000ef2a58e500000028da15a10000000886635320005f66dfa8b1380000007e282b40000000843a078100000014c70122c00000028b8829d8000000c9a20531⟩,
  ⟨10000025221,104481,24,0x5e785ae34000002e4e965bc000000d9dad2300000001ff6b337400000314facb8b00000030cef1ff8000000776bc41ec000005c7e6f26b0000004cdb3c620000001f470d873000000303835020000000a366ce3600000076d9b3764000000902ec0790000004af8a7c74000000caa081ff00000028ba9c7800000013d666b65000000258c16c2000000135ae58fa0000002f9814fec000000f3ee50ef0000006ed804b680000009fb20441⟩,
  ⟨10000055251,104481,27,0x113eb8d9e00000036c95e7fc000001526170d1000000420cda018000001082350f5000000204949b2c00000093af1f97000000594845b7000000156b0f41b0000005738b8f90000000eaa8dc100000004658b0688000000fd72c0ea00000047792dcf40000027da0b26900000023fa2863c000003f6ae99b10000003a799f3a8000000d77074120000004d1b9664c00000080e0493f000000434811584000000c9a243d50000009208105ec0000009fe22e9300000030898b6240000007f680e1b⟩,
  ⟨10000175371,104480,31,0x7f698b4b000077e3aa625ec000000b02188a600000159e8dc3c800000101e7571f000000323b554dc000000c46952cf0000002ed9d04b0000000caa12c370000002f9846dd00000011d250fc800000058d9c01b80000019664ff3300000055e83ef5800000100a0dfbe0000014068b4830000000e964b01500000028da2b1a4000000a12aa2f10000005728a8a780000024e66a1d3000000533a22a28000001463288da000005f85c2065800000840e86bfd000000297c946040000015e68472d00000020780ce4c0000013ee432540000004a4a08e8000071f776e17e8⟩,
  ⟨10000205401,104480,35,0x155318b3f000000959b5ebf800000084e7775f00000055a8dd740000001df27635b00086aca5956f34000000b7e54e9300000022194abb000000097a729c30001a20088c7a3c000000a5ed14d500000027f93cafc000000f3a4f1b200000027f83b3c000000084a8ebdc0000002458b628c000000a222d6ca00000032a93596c000000b9e6926f0000002d58241900000026f70743d00000046ec9cffc00073c37206e6f0000005a3b149bc000000836a3f730000001fa98d3b8000000fee833cc000000678a0a264000000b2a4260d000000abec0975000000444301c4a000000420906c8c000000b9e0174e000000530b01884000000a12600c8⟩,
  ⟨10000295491,104480,34,0x3328e3898000000926580e100000037895976800000273e964120000004978d8498000000b0294da80000029dc951f700000020f6f3ae400000040a8ce06c0000024a732d7c0000002c084a9bc00000b896d24f2000000492848a7c0000009fe11b5f000000cda83d84c00000152f0ddf5000000abebaf300000000a126a19c00000036c82815400000264e69e3c0001a38798275b00000013de4847b000000a50c9d9e4000000a17274e7000000267818b3800000157a25dc2000000603a16aa0000000de24572300000046e894a2c00000104604ae50000002b28913e000000366e61c5b000000689905f700000cd52620f9a⟩,
  ⟨10000325521,104480,29,0x129ab97b1000000eeb8e21c4000573cc2b82d900000022295a640000000d4715c640000006e4cd4f6c000002e4e745dc000209474ad0774000001067330b60000002499caa7c000001426714180000005a88be24400000114a6e820000000abeab7c500000010664db730000006ed8328ec00000198e2bac700000037eb26d3c000000b3ea9b360000004a69a62280000013d649685000000524ca558c0000084e70917a0000002638979a40000014cec578d00000033290ef9400000152622b0e00000028898328c0000013ea0065b⟩
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem checked1_96 : CheckedRows 100000000000 510510 10000000000 63338216280 xs1 rows1_96 :=
  checkedRows_sound (w := 104481) xpos1 rule1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def rows1_120 : List Row := [
  ⟨10000387891,104480,24,0x2d9be1db0000000aca1849700000021385b438000001472d680f00000037ea57110000000e4e12a8f00000057894a81000000107e71b100000003248c59ec00000345e911c900000046d842e0c000001652d0391000000222bbd88400000089e0ce5c000000341826ce4000000f9e68b08000000224b9ac00000002072e651400000074a893fcc000000d9b23863000003edbb8c13c0000007f7226540000004d1887aac00000ee06a064a⟩,
  ⟨10000417921,104480,30,0x3269e2818000000b2a37593000000288b5b22c000000d3a767ad000000341b5761c000000b7ef553d000000540ad4aec0000012be7400c00000187284fe8c000000bb6d2ee60000002979cb5e4000000f9ab240a0000002e7a473d400064b0faf0a8a000000a1d940d400000016364f248000000452c381ac000000b2a4dd9300000038fb342240000019f64d05200000035daa8fc8000002b822a2e80000003a28a4eb4000000a2e67fe500000659da9dc3c00000a31e85ff300000022eb91ed4000000a524429b0000003e198f980000000d5a229cd⟩,
  ⟨10000447951,104480,32,0x285b8df2d0000000ca655b700000002938d2ea40000018633454c0000002c78cfccc000000e6eb3c1800000036694dbc000061bcc272c0600012285fb44a1400000152e302ac0000f56bbb408240000053066e4400000003ed838750000000c7a2c2b200000020492ce88000004d032acd100000070eb26ef00000015e227d680000001fe89e52c000005812474100000551d59196a80000014f6064ac0000004cd8163e400000355b24c660000004f5a8de94000002702e218600000035da085840000017c300e3f0000004078030c4000000ba2e061b000000537b016b000020dca6000a0⟩,
  ⟨10000057561,104481,24,0x3239e299400028ef2635c01000000605cd6a84000000c46f5419000000429cd28e8000000b4ed3012000000530ccb9a8000003916315c30000004d6a40e9c000001582ad86e000000251934ef0000000eaeac5ba00000120bbb0634000001f6a0bd1e000000d0292f36400000084ec75b500000024e89d2d0000000c462674f000000470b96dbc00000159e247770000003dd80d7ac000000de202d4f0000002d698b24800000198ec01d9⟩,
  ⟨10000087591,104481,31,0x8c678f6600000027ec5b4ac00000354e36c420000002859d90200000016cb361a50002bf7049515a4000856f96f37a80000002cf9c4914000000c7a8d2ee000000689c340b8000000b1e4cd0500000034ebb1e940000008d26bfdc00000039bb2fc58000000a364be970000003038ace1c00000125e48f7800000036fa23b2c00000147a28a85000000f71ca0448000000b4e677c800000022e81bcfc000000f8626beb0000004d6c96a600000011ea64968000000213a0fbe00000011f20312400000054c80b9dc00000a22ea1dec000000c24a86d10000001f66012e2⟩,
  ⟨10000177681,104480,34,0x393964514000001066385a00000002d6b5f0cc000000c5e3785400000024e8dae98000000a36f6b6a00000263c8d9e800000007f61449b0000003ab950c000000011d233dcd000000263b48834000000e2711e2a0000002fda44170000000892d0ec9000000275843a8c000002afe6fe7f0000004c2aba038000360c822d8b70000001fa9af364000000a4e2af460000002d9b25ab8000001066c941b000000f7ec239dc00000256b083830000009dd89e43000000083247891000000591b9dd3c0000012b2a771a00000037b899998000000a2ee52a70000002f390f570000002cd243222000001865a0bfa40000015da60c4a⟩,
  ⟨10000207711,104480,25,0x35def6994480000004569e3a84000000c9a98d8f00000036c9e2fb400000180e180c900000028495fd680000014ff36f8a00000031e95bd0000000168f15804000000680a49bd0000000d06724a90001cb0aabb885c00000099a6dfd8000000332bb6f8000000085aacadb00010bc00bb26140000008fe0be5100000035c92cec4000000d3a095e30000007e9b2281000000114a8777f0000002a8c9a1480000045ca04f3a0000004c2b12778000000eaa23b61⟩,
  ⟨10000327831,104480,18,0x410860c180000014fe36a5b0000004aa857be0000001fdeb57dd00000022e8cd6a00000068033354b0000005a38cb6600000011d2f2b380000002679410e80000018e6ed9db00000053782ffd00000010424a7d40007413f9ba43400000018dae807200000039bc9ee0800000117ea3dc70000002978891ac0000010464224f⟩,
  ⟨10000452571,104480,20,0x2d9860584000000eaf37af30000003cf8db2b00006ddb96152d900000069fa546e40006fc5ceb41a30000003b09c8eac000001fb21068200132d0509bb96c00000113ecabef0000003248a6ce4000000fa627e5400000033f911c98000002b8a045cc000000413a90f280000009c203e600000004d4a0cddc000000dee432e30000004c288b9a800000100a20886⟩,
  ⟨10000482601,104480,19,0xa189ae5921f0000002d985fd7800000098f361bd0000003e68d56a0000000a2a154250000003b98d01040000018c29360600000105093eab0000000a5e6fa4b0000009c59392dc0000012862d99500000049792a79400000096208d2c000001a998966a400000126a8499500000035189146c000001492041520000002f9907a70000000d470100b⟩,
  ⟨10000092211,104481,26,0x4568e2894000000c1a78a0b000000284be1f64000000bce162c80000003118561f4000000b02f399600000064884a854000000baa1295d0000005968c64040000010d2b095600000026693ba640000027260e1ab000128d419b573c000003f0a4cc71000000b1eaaf9d4000000aa20a529000000578922b64000000f1a685620000003a7aa1184000000a4e27e150000004bb99f79800000168e6683800000d7af9141e4000006b3202803000000369c89db0000000832205ba⟩,
  ⟨10000152271,104480,21,0xe96b51aa00000042fc520e00000022be545a400000030684cdd4000aa1aee92a170000002d39494c40000013d66ff2d00000021293a7800000012be2d8250001e46a68322880000012bf0c55b0000009f582de400000010be0909b00020805eaa0b24000000f9e84a87000000a46891f900000013b28471300000053398e24c000000f76c2c26000000864b8588800000099e40b29⟩,
  ⟨10000182301,104480,25,0x14fe986aa00000049185e4c800000089eb68ae000001b808cb09c000000da7321e900000034e847d700000010833172a0000002669c050400083651e498740000002f3b9e95c000000f9e475940006a819ea176a0000000832a5a9d0000003e99169a40000008bac583b0000001f8a953440000011f3049db0000004cdc1208800000093a041f700000028498d200000000b66432c6000000362a09ae80000016220233e0000003e1907a3c000000f9301c87⟩,
  ⟨10000212331,104480,43,0x270463897b00000024e8e0e080000025667825b0000006deb5d7bc0000027871648700000022eb5826000000212695b5b000000270c5453400000244694886000000996c4ccd8000000c8e5263a0000004d4a4919c000000e8b119e80000002a88bf198000000aca0fa5c0000ba7738bda0800000150a6ee670010bbd2cb2fd6c0000007e22ba180000003158ae5140000026d28b63d000000267ba8e2400000124aaa142000000260aa2c240000033db2662c000000957c98f10000001f6a852db0000002e7b140b8000000aee64ad8000000bb1c10ea80000009aa636c0000000221b0d8d8000276b3ea35a400000031180cc08000000e6e42a3f00000cf11909c8c0000015e6425d40000002e8989728000000c1a023870000004fea848a4000001b5700f0b000000cd8800bb00000024e2a002e⟩,
  ⟨10000332451,104480,23,0xbf698d7600000024e8dcdfc000005cf215cfa000000573953c38000000d8a947d30000009a1c4edf800000219332d6d0000004fbac21400000017320fee60000004418390b800000ce3e0d6ac00000072c8349c00000010a72c08e000000212aab25c00000117f29f4d00000047aa27b2c0000049bea90c200000124d82315800000129ea79680000002f389a9cc00000087ee326b0000010778878d4000001f6620892⟩,
  ⟨10000362481,104480,30,0x2462e2965898000000fda77f0a0000064d785f4500000015ce95ff30000002638d78d0000000b1f35d89000000a5bcd6138000000a4e74c45000001dd6c50f8c000000a523434d000002a59a48f6c000000c1a11f8600000028dc417f0000003d8acfa2e0000002979be44c0000009fe6e0030000002d593507c000000c224ced600418257eb2e1c000000f542ead7d00000045ec29654000001352aa2620000004928a7d340000011d2a8a300000003cfc1ec4c00000956327892000000207c922700000034f70412b00000072bb0f07c00000214a00b4f⟩,
  ⟨10000401751,104480,31,0xbce58e8a0000003419e213c0000010d2b53500000002aebd3a94000000de2b44050000004a1850a6c000000b1e33d9700000020c94d59000000926ef328d0000006de8cc690000001046f2f6500000042e94b7e0000000b96f2add000000227b44980000001d86f07ae0000d79139bd75c000003ce30eb6500000036993707c000000b7e29d9d000000410b20b800000015268772b00000032989ca48000000f76c6811000000de2b938d40000014c664601000000362c91564000000aee83a41000000c2690b2b0000008b5f2121e00000028598235c000000c2e20808⟩,
  ⟨10000491841,104480,29,0x60b6b87030000143d98dc1e800000098eb5f38000006473ad44fc00000089e94ebe000000320850d8c000000d3a13a1c0000005abcc8710000000d46121550000003e98bf07800000084a8fba100000032683b9100000012468d035000000306a31b3c000000c56cbc780000002818a8f30000000e4e49be30000001f89a2770000000d76089650000002c099febc00000173726b0b000000263b1aab0000005306c600e0000004d48176cc0000007eae26b200000020dc04d54000000a2e2131900000081ea03de4000000b0240b3b⟩,
  ⟨10000011361,104481,35,0xd0639597000000378ae32d000000087e579760000002e8a5744c000001492b545b00000900b8d4778000000aba54f9f00000045ead27c4000000886149b800000039385215800000143e14479000000227cd0f0c00000089e33aa3000001c92bcd79000000192312dff0000002f3849a8c000000c1a1237f0000005ae9c666c0000011f2f0b35000000254c3cd68000008ac2ad9af00000038f8b5b4000000088a2bfd90000003f09af5c800000252eeaca10000048e4a26388000000f9e297a00000002c9ca408400000212205dc400000059f9175400000010a2a5015000000224991a20000004a96e443b000000204b0560c000017b66a120e⟩,
  ⟨10000131481,104480,31,0x160658deb000001782be2c9c0002e77c2584f000000064ab5f870000000aba57a36000000bf49d06c800000143e1320400000021fc4bb90000000cf252921000000c2abca17000000162b30eb40000003698c0c20000000b670dd9f00000026abb6f0800000b11aaba5600000059fc2d5b400000138e0b50e000000350c2c62c00000102a0ae46000000537b27a2c0000021e2497ca000000267ca269800000355aa76af000000b1ea1cf88000007b3a470100000002849942bc000000c1a03e470000002fdc0e38400000143e82faf000000531a87a7400000104621e8d⟩,
  ⟨10000191541,104480,31,0x87eb89430001d773885a8e4000000a06565aa000000224bd6a900000011f2b576c00000067da53d9c002dc497274ecf0000005318d020800076172693e6a00000023fbcdb78000000c56131f6000000329a4bc2800000153eb2ad10000002138ca59000000102ad124000000020394088c000000c9a4f84c0000009e1abd3880000019760f40a0000003b68b66f00000011c2687e8000000542a20eac000000c3e47dd7000000222a9b97c00000162a269b0000000cd48104f00000015e2a2b4e0000061c2b056c00000016ba012a9000001eb99043b400000163660749⟩,
  ⟨10000221571,104480,36,0x216ce5d2c00000167e3873e000000b7285bf280000014fe56d4500000020ca5aab00002cab02f5c320000021398d1ba000000241a545c90000002459d12000000009c2b422700000024eb4fcb8000000f86f3f1d0000007e9c4f42c0000056df31d4b07334dc7ea44cb40000007ead0ee70000006f9a42918000002a3e6f8d10000005b29bad18000004d866e89e0000018008b9b30000000c462cadb000000555ab2aa8000000b5a4c92c000007155cac9740000015324acd3000000879b28c1c00000085a89af8000000254a20ce4000000a230828e000000362b14f7c00000084a23f0c000000212a89e70000000a164245d0001cf8ccb820cc0000018ee60374⟩,
  ⟨10000251601,104480,30,0x28c958961c000000024be77c2b0000002279deb64000001526976d100000058895d228000001b6eb6aa300000055a95a0c00000079a236774000000518952fd80000008d2733800000003abcc91bc000000b920efb1000000968a35a7c000000f9a6d3f900000053f8b3714000001cfa6cbdc00000028ac3296c0000021ce2a33a00000042cca2008000000a16286350000004d6c9c2fc000733bc2a62b8000000266b0cec400000081ea30f400000033288c20400000095302ecd00000028ac8a5fc000001582c172900000022288260c000000812803ad⟩,
  ⟨10000371721,104480,30,0x2ea86583c000000cf2570b500000052485a62c000014a52562160000001fda56f54000000fa674e240000003568cf79400000184a319800000003aa8c4d4c000000f162d80a00000045e8327b4000000ee60c6ac00000020392f5bc000000a066b1f20000006959ac5f00000014420ae6c0000007d3a29d3c000000ee708e1900000021f8a18dc000000baae82f30000019f8b173bc00000168e0517200000045e813e5c0000010a26418f00000026098c368000000e96222730000005db98898000000149261315000000216c83044000876ec620547⟩
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem checked1_120 : CheckedRows 100000000000 510510 10000000000 63338216280 xs1 rows1_120 :=
  checkedRows_sound (w := 104481) xpos1 rule1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def rows1_144 : List Row := [
  ⟨10000384237,104480,21,0x222a5918600000026a9603040004d8496978700000002dfad081c000003946d32f00000004f18cbf840000011863296d00000050984319800000108310b2500000027584175c000001502cff61000000591a39608000000aba6d34e0000009cea3172c000002ffeea726000000267c251700000011c2c8a3900000021f89aea400055eafac48bb0000001fa904c4c000001db62102b⟩,
  ⟨10000444297,104480,27,0xca6b9175000000b69961e6c00000120a37c970000004418dd5b4000000cf276ea2000000852859d1000017eace1648b0000b10d58d477c000000aae94b6500000035c949a54000000916b23c00000005318c3df80000009aa6f6eb0000001f89b3f3c00000864a4cbc30000002d59adb88000000a2e09f33000000350c269e8000000b5a278750000004c491b8b400025213a266940000003328178c4000000d3a24dee0000008c1a0f670000000ccae39e500000159998ca78000000a2ea2f2a⟩,
  ⟨10000474327,104480,25,0xc1a996230000004528658580000011de383ea000191165960c08000000bf6369bd000000411c5084c000001346f3155000002678ac085c000000f92efaa2000000281abd85000000099e4e6210000005b2935a6c00000113e8d0e40000001fe8b0498000000982ebb9900000685582d884000000c5e494790000002d380fd10000034eb623c5a000000323988590000009d4321a82000000260805288000000aee012e500000028da019200000007e320557⟩,
  ⟨10000504357,104480,45,0xc3e1942900000040a8645d000000101e1863f00000041fa5cd2c0000012aaf67860000004c2856394000000b4ed4db20000005eecd17ec00000269e327ea000000572b49128000000fa7121e50000002ab8c50bc000003c9eb0f45000000224941e8400000159e306390000005b2ac174800000450a305350000002e4bc008c000000ccaaead60000002589399d00000010d20debc00000020dab38c8000000b962bd1b0000001fd9ad64c0000015168b1dc0001e970a8a835400000101e48a31000000342a225800007e91d2284c60000002cc8a0e2000000165a273d000000045ea1ca800000008d307197000000576b131e8000000a1224778000002796c904c80000016ae840070000002c788edc8000000952822670000023f0a87b90000000a1201bfc0000003899067ac00059d22a4118c0001c64d9a029fc0002bb48b0088a⟩,
  ⟨10000113967,104481,37,0x812f90740000004b8c633a4000000d5a761270000003c68d701800000080e552d600000022ebd41fc00000080e9507500000044f8d32300000010e25451b00000b7788cec58000001442cfae3000000c72b3d8a4000002deecf1330000008ebabac7400000085b2e9640000005bd934e340000013520cc59000000234a3106c000000c9a4c3a90000003e4b2d1240000011c2cb4020001f9a8a8aca58000000cb60a734000000342a27e7c00000080e08eaa000000216a1cac400001bafa05fcb000000227a176c00000014f60550b000612315a92878000000c3e649fc000000311a8d914000000a1622e67000084176888aac000004942818a7000000e04806014000000aca400eb⟩,
  ⟨10000143997,104480,33,0xbaa597e30000005b78dbf8c00000150a76af000000c0fc8577bc000000a4eb49d10000001f88cae18000000be6929330000a6e699c95e80000010e251f5e000002a74abda24000000c824f37f0000009d78ba2a800052de8e2e76c000004086c3355c0000008baacbd10000004a1ab2a94000000fc32c8a000000055a92eab000000207e8ae480000002949ab70c000000d0aca80f0000002ae8a77d0000001c4e099ea000000212825b10000000a4e47b08000000212a1d32c00000084ec742e0000004f781c038000001d36e6ef10000005798989dc000000b4e24dcc000000285b11ed4000000b32a2dd7⟩,
  ⟨10000234087,104480,26,0x3208e17000000008ba77e55000000ef0ad3e1400000129a74a840000004959ce614000000a4e6e21700000028d9382ec000001b0f2e0620000002e5b37058000724d026d8aa000000413b350000000008aa0cdfe000000251a323bc0000024e2ca86d00000023fc21af8000000892080f9000000671a202e8000000f86672a600012801981ca5c000001efe26ed50000005b2c9ac800000008fe468880000008b7a96ec8000000e2704a6c0000006e3a0caf800000805700691⟩,
  ⟨10000264117,104480,25,0x76be194a2000019973b61a700007d6b7f3685400000037d9d6c28000000baa342c2000000324ccd598000000c46534b2000000293a46ac800000171a509190000004079b9c880000016f60db03000000aaf9b3a4c00000dd268bf9400000026782ee4c000000f9e6b73d00000056082a1dc000000d76891e7000000240ca42b00000009faa73060000001fa90cdb8000550fe2826f6000000342808f7c000000c1a609840000002cfc825a80000010bf204e4⟩,
  ⟨10000386547,104480,27,0x16ca1891b0000003c585e6800000009c257814000000306a5ad0c0000025fb366700000007a1bd82a8000002192f602a0000002c79d0e3400000085ad396d0000002ab94df740000008fe132330000002678bda10000ada472eea6a00000025483549800000084eec5a80000a76c3b31204000000b9e0a38b0002579a881b62c000000c4605319000000240a13d5400000882ea4d6c00000032080fb4c00000107ea3b6c0000004a480e97c000000fb70264f00000090ea02978000002162600e2⟩,
  ⟨10000506667,104480,28,0x2fdae4be40000009fe976250000003b985c1d800000091676c0c00000024ec5a47800000097a567e50000009b3c590200000011ea7424700000047a9ce54800000093a131e0000000212acad4c000001c3a31cc00000002a8b44974000000f16ce6ca000000a5bb37a1c000000b020d8e00000001fe9b17ac00000155669fbd0000005499a72b4000000cb6299dc00000054ba25d8400000156a478d4000000216b9b8340000008c6a504f000000263a919100000008d2c2e3e00014bf40b0757400000120ee06f1⟩,
  ⟨10000026187,104481,23,0x7fad8453000002c8dcd9f5c000000836b61620000004c7ad7948000005dce35c6f000000495b5376800000081e3458c00000042994dddc0000009d6533c60000d708ba40260000000b7e4ec900000aea1f9372a80000028deeda7400000035192d73c000000d76c950f0000003899250ac0000043f6483fd00000064189ccf00000027aa06d2a000000545c9a54c0000014c7057390000004c4814a980000024e301cc4⟩,
  ⟨10000116277,104481,36,0x6c3a63c3c000001f6618b28000000266ae08b8000002a82d811a0000004f1959c840000009d6f602800024780c9d46700000018c214d3300000045fbd317c000001552d4a6a00000089c9ce55c00000101ed385d000001341acc0880002b4a8731ab00000002e8ac33ec00000097a904a600000021f9becb4000000ec28dda1000000eccab1dc40000012920c74a00000028b8aefe8000000b26cb9db00000037ea2cf680000059b6e96f300000027f91d3a400000d8570691600000083da19318000004833261b10000004c4817538000000b02059a40000003038959f0000000a2ea539a000000258b8d4b0000000be60337300000032ab02a18000000e2600235⟩,
  ⟨10000146307,104480,45,0x10bef8b610000003f59de240000000bb6f6d3f000000227a59180000000d4675d960000003a88d6ff80000149ff159e1000000420c5522400000b81e7529d000000a2cad0d4c00000165ad38a90000003e194cb300000024f2731230000003e1bca34c000000a2a1255f0001e8994c48d0800000093b121350000004778468a0000000ea230b8300000a4cc942740000000aba0f5ae00000021fbbb898000000c222dfdd0000003bcbb74c800000792e0d44d00000030f9b4a040000009024d037000000297832b94000000b3e6a86c00000042e9a54d0000001196a82110000003a2c2026c000001daa07e6d000aa4974a1ba74000000cb6c697e0000002498130b800000084b24b37000000612a90efc00008915e2326e000000a50a8983c00000168e61ee60000002e7b05930000000ca621417000000ac7a83c340000011eaa0512⟩,
  ⟨10000266427,104480,31,0x7ea3975b0000003698e24c8000000c2e7859900000046ea5b65800000131236d090000002d695b18800000c13a167b0000000258cd6964000000a525446a0000003cf84b368000000dee326a4000000285947bd8000000f16b099400000023f840e9c0000016a30f3c200000064a83a53400000300e2df120000005729b158000000084e2bcfe00000020dca2718000000962a89420000002b2921aec000000d46867a20000004d4998528000000b66a5dd10000007a9a13a90000005306a474800000021380dc70000000a4e43375000000920a8b5540000009fac1df4⟩,
  ⟨10000326487,104480,26,0x45f9e21880000015e6578df00001d0a68db5f800000097ad66ea000000251ad8aa0000000a36b3899000000203bc8d6c000006faa11f8d0000002248c7a1400000098231a850000002e79c2338000000bf6ef32d0000002c9a3226c000000dbe4bc8d000000581c2ea040000012e2ab378000000306820ec8000000c3e48314000000356a1f96800003ff3b0663c000000324891030000000bcf236ab00000023488b79400000138e2255d0000005b7a88c48000000e6ea213f⟩,
  ⟨10000356517,104480,27,0xa26ad9619000000524c613ac0000020e6b792d00000025eadc98800000087ed64a80000002128588bc000000f3ab4c8c000000497bcf364000000b6733b890000005c9c4aac00000007e2528160000003a284912000000089270c29000000b4bcb4668000001c3b0b06c00000037b8ab09000037453b0ab8300000020c828f88000000c9a8689400007021189910c000023576458d700000028b98c87000000129282ac00000002078892ac000000fc221ccc0000003c6b070f000000118620b76⟩,
  ⟨10000388857,104480,26,0x45ec64e7c000000c9a38f6d0000006449dea5c000000d46b78700000004bba4d4440000062c29323b0000003418c933c0000008871096a00000042fa41638000000c0e0f61400000031eabad2c00000224f0de2400000038fc34d14000004d920cbd80000009a2b32b80000001186eb7bc0000004148a8cb0000000ea229dcc000000879826f2c00086d68649b52000000350823d04000000b92e7e6e00000029791b318000000d0605fbf0000003569906500000027860283f⟩,
  ⟨10000418887,104480,25,0x13d679077000000204be3438000000836183b30000002f39df200000001652774dc0000001f885d218000000a06b63e2000000308857520000000d3a3550e00000072594f0a000000089e72f860000004a4c48a44000001e1aad57500000126b933934000001b56cc58a0000003e692525c000000ef2292a9000000222aa33a0000000ca60798a00000020d89d9b000001592706dbc00000107fb8b2cc000003a7281ee10000ed917b06d0800000461220034⟩,
  ⟨10000508977,104480,28,0xb3aae5e3c000001882390af00000039bbe3f54000002c37385070000010eb9df008000000fb637afa00000022495be280000013b2757160000002edad5780000000ba2d54ad000000ccccd3c3000000113e142bf0000005429ca09c000001502723940001175ff9c6118000000a4e0fb2a00021658b9bad7c0000008928e63700000042e93849c000001d72acf0100000028a92413c000000fb666d1f0000007ec9123ec000001136c47a40000003bcb0d618000000bf6817c300000038990384c0002d1f52609c4⟩,
  ⟨10000028497,104481,25,0x165ab9628000000441c5e21c000000d7216d9f00000053f8d41b8000002cea74e0a0000002bbc4cc1400047ce1631aa40000003fb9453a0000000a52cf718000002547bb4f34000000df70c76b0000003c5c2fba40006174e64acd80000001fe82a8f4000000d764a2000000003898255b0000000cca680e60000002ab91c9d8000000b0326ec4000000275a166fc000000c5e63e6800000053db0e1ac0000011c322bff000000204a82788000c75d064057b⟩,
  ⟨10000148617,104480,26,0x3e78e33a40000426f23611f000000326b508d400003148633ad300000139ab4a13400000287711074000000885b440f000000126b10f7b0000006d5cc2a5000000101e5025800000021fabc310000419ae70d8e4000001340a361100000018dacd831000000326b329f8000001e526c20200007f7d98a8bbc0000007e229a1a000000581ca557800000104e290150000002609a2870000000836888430000003ceb9781c00000080ea38190a91c1147c8a72800001d5d641703⟩,
  ⟨10000208677,104480,34,0x2c98e0720000591c8eb802f0000012c085c9d000000ba7ad6d7b0000002c0ada528000001ce215b0b0000004ac8569b0000001af31328c0000003b0a4c6f0000004c1e123c30000004fe9489f8000000e8ab0a4c00000039bb3b66c00000179f0e29600000093993251c00000088a0c6fd0000006c69b183c0000009820c47700000033fa2e5000000039024b604000000204ca0bac00000101e27daf001e2a85891e02c0000011ba866600000006958995cc000007d7f051470000001fea93538000000be60238a00000036c888c1c00000096241b2200000126e8061b00000012ee6181e0000002bba04528000000c4640e1b⟩,
  ⟨10000238707,104480,23,0xb2a5922900000028b8632f80075e695738cab0003797eea614180000010bab7bbc0000003ab8579340000013eb35e0600000035cbcda4c000002336d17b4000000510cbe2b000000a052cf18e00000037dbbb598000351f5e0ed5c0000006189af79800000120e4b5210000005b29ab87000000173329f7d000000537a27324000001d2a09335000000531b22470000000a12823b20000002d5c04f200000007f6a02ef⟩,
  ⟨10000268737,104480,28,0x83cae37dc00000192298ba80000002fdb6174c000001636d65300000002d3ad6dac0000013eeb55d00000002ab9d10440004a49fab361f0000002b2b4a550000000dfa721e90000004838c68d4000001582d0dcb000000dd3a39cd0000001c42cdbf50000002ea8b1350000000836ac2d40000003ab92fbdc00000113e4a2e80000002ca99e6e00000012be25b2600000023189604800001650224ed1000000612c8e020000c2b4e6635ab00000025e88d3680000012d602bcd000000a9498ae440000013b242524⟩
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem checked1_144 : CheckedRows 100000000000 510510 10000000000 63338216280 xs1 rows1_144 :=
  checkedRows_sound (w := 104481) xpos1 rule1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def rows1_168 : List Row := [
  ⟨10000391167,104480,26,0x1a60109d8fb80000010b315b59000000204953824000000b7e9356800000044fa4c0c40000088b212c760000006d5a48d8c00000144211a140000001feb3774c000002c7a8b8cb00000026a82d88c000000e8a2b40700000031ea22d9000034d0062874800000042ea213740000017f707978000131d30b1e4640000018daa6bd000000027e919944000001713057f000010c7e7913640000000a1222ff50000004fbb0aaa4000000b1e029d60000016a1905abc000000db30110c⟩,
  ⟨10000421197,104480,39,0xd8a787070000003aa85fccc000000b2a57ad2000000270c5af580000012d655c5200000071d8d70fc0000007ea55afd0000004bb8529e40000012d6342e600000063bbcec08000000f3ef36e90000006dbaccc800000009fa124ba00000051c8444180000007fa902b3000000270bbffbc00000081e2f6b900000023fabac3c000000be64e7a90000003abb39d8c00000093a8e4150000004418b7f30000000eaa4bd3200000053092a5f40000050060a21500000065cb271400006e2336497e00000004a7b2521800000225a0794900000023fb1b050000000c9a66b08000000260c16ae000000107e83f340000007dd80a978000001be6010d100032fc42803968000000886608f8000000203881de0000000c56a0205⟩,
  ⟨10000030807,104481,26,0xd0b9e5da8000000f16b91ef000000317a633cc000000d7657b0500000025ecde838000001336970fb000000281adaaf0000001082146490000017f3ccd3400000015cad3354000001ee79bf318000000f864edd200000020483ac58000964af20cb9a0000002668a8884000000fee2979c00000020d89e6b40000011f205f23000000324a1669400000269ee4e07000000293a8e3a0000000d0ae2e6c00000020c98369400000129a8034e00000035d880868000000d4220119⟩,
  ⟨10000090867,104481,25,0x8d2781680000007d6c5d6b8000000926368250000001fda555780004a7002943ec00013b74394e558000000c571128f000000572a41c7000000162aaedbf00000051c9b6b50000000b5a4d85a000000227834198000000d722a70800000020d82682c000000b56098490000007e8923e400000017c2c844300000051ca205c40000008aa07d8c000000497a192b40000009fa839ff0000007d398e7cc000000cca029120000fe327903ff4000003076c09ae⟩,
  ⟨10000120897,104481,26,0x28a10fa65dd4000003707195980000003898df71400000129e17bec0000004a6ade63c0000010a316e58000001e7bcdb8f40000007fab52ed00000037d8cb4ac000000a22913480000005c9a2d0f000000168e2b2ba000000ea5ba9abc00000129e28e59000f4111bba2248000000ef24885e000000297c20c440000015e667e2a0000004bb819698000000ea225bfc000000324895b0c0003427be63a9a000000203b84958000002b1f209de00000041f902240000000f86c0272⟩,
  ⟨10000150927,104480,29,0xbf658e26000000342c59a6400000129a3641800000035c856d1c000000bb6142840000003429d0890000000d9af30230000002818c95380000021e6b1f38000000350a40ef40000010a66fe620000002cc93f5a80000016a22fb170000004af83b370000000de22d359000000258bb3ab00000008132cb4700000026a92b26c000000be6a9c460000002859a47f00000024e6a883d00000054fa1fa10000000902e59fd0003de6188110dc00000085a0402a0000002f3a8f3dc000000d3a0397e00000022e88bbc4000000946404e8⟩,
  ⟨10000271047,104480,46,0x2eda64c38000a27ca2b86000002546518dffb80000023f6d7cc80001d098485b7a8000000b1f165830000002348d8a5800000118655b360000014b28d6bf40000015ce5204e0000037b0a432e00000011baf02a0000000b37a3bb100000014c26edaa0000002b2b3a1fc000001312ae0a0000000581cb80a00000017866dd5b0000004e3b335a0000000982acb1a000000537ca82a0000000d8aa9b6b000000d43926270000000e9f097840000006e6aa5b200000014ce28fc30000003cfca2ea0000002566c86860000002cab1f1c4000000aca4765a000000fcbb1b3ac000002c1e464f900000028d81876c000000cf226029000002fbb894d2800028b95e652910000003a5b13f540000009aa64bb30000002cc8921280000008c64316e000000260a8a5e0000002216217cc000000341805e7800000113e41615000000560a819bc000003af6000ab⟩,
  ⟨10000301077,104480,31,0x15b5bce39578000000389add8b80000008d2375860000006a78da2fc000000f86959cc0000001fabd65b80000012e2747a8000000231c4fcf0000002c7ab3b370000002b28cc668000394cd6f27650000002d3ac934000000119611467000000cbc9411940000016ba8f4da0000003f6bbb8b80000016060eab10000005339b69680000019070d4c100000046d8b0f80000000da60b11b000000266a2b734000000f3eea68f00000044d89bc0c00000142646a1200000059fa199e8000000f9a85837000000434c9318c0007e6a2a038ed00000020388ca580000015ce408b1⟩,
  ⟨10000395787,104480,25,0x179e586b000000023f8dda9c0000015ce751870000001faa538a0000000dbeb44a7000000a9b945cd4000001052d0343000000212b3909400000153eec22c00000053792cc7000000100a2adf300000058aca9e9c00000115a0a40f000000470922aec0000010e32811700000049789daac00000099a45b830000003a8816ac0000001346242dd00000041098e25c0000011f20341900000027eb0cd380000010b2231b000000038f989db4000000c1a401b2⟩,
  ⟨10000425817,104480,34,0x295ccaadf158000000a52d795b0000008d28dd184000000b96d658b0002b10e895357c000000eae746f8000000288b4f29c000000de33394200000051c94dd80000000f3b12c880000004d4aca1d400000193a327e0000000341a493e0000000a12520f70000012268bf4800000008ba4f3450000007e9bbbae0000000b26aeae40000009eabb8730000000e3eccd3f0000002638310980019d3d9aec27900000030392c690000000952eb17b00001a649ca60600000011f20899a0000cd35cb1c69c00000115a85c2400000030fb16e9400000105264f8c000000288b92820000000b0283f7f00000058dc863040000016ba20fc5⟩,
  ⟨10000035427,104481,36,0x3a78e1e4800000171297c09000000320a5d4240000008aa373e000000037ea593580000008ba349bf0000004349516a80000007f613e970000005558cf2f800000087f1224e0000003f09c82d400000084b1178c0000004d1842a94000000f16100c5000000351ac01e0000000a2e3002c000000329abedd0000000d42efac7000000573a39efc00000102b2cc56000000369bb2c1800000089e0c8040000001fabb1838000000b9e6b6f60000002f3a2dabc0000010824a9490000005558220c4000000bf6254b800000042cb14dfc00000101ec32a900000032090bbc000000113662bb500000046190a4e800001899e01757000000d26b03dcc000000c9a20ab8⟩,
  ⟨10000065457,104481,39,0xee659550000000dfb963d2c0000016a2174e100000037ba5ce5c000000c1ab60210000001fe8d13c80000008ba73e95000000524c4c9a000000131e11ac60000003c5bc68b8000000e1230dbf000000260b40c20000001ce20ff2b00000058a93f468000000a224f78e00000025e8bdbb8000000be62ee04000000203a393780000017964dcba000001536bb484c000000d8b0cd850000002588307280000009fa2b7e400000028a8ac79c00000093a0a91100019ffe09a9b80000000a12892a70000003628228e8000000a22281bd000000329899ba000000163643e0300000023180f47400000093ae3a5e00000049790be4c000001286e2ce700000027f80ab0c000000e96c1f42000000341907088000001442c163b⟩,
  ⟨10000155547,104480,29,0x494317b9300016b2c185d8c40000077a214cd700000033ca5308c000000ef334ae300000050fb50434000003932f3bfe00000035d84d69000000243af2a4b00000024eac2c04000001bcb10095000000fdd8c012400000131e6eab90000003c6cba8cc000000d468d54e00001086f82f860000000db28b54c0000005ee91f718000004342a6acf000000389b988d800000083225f850000002a89121ac00000100a04264000000275c0c5e400000135222cc2000000cbc887df4000000d06a1c230000008cd8048a80005b2be680f67⟩,
  ⟨10000185577,104480,27,0x7fa797190000004c2c6259c000004b9f16cbc00000039b8d85e4000000fc336009000000227b56ca8000000a5e34a10000000224c4b9100000014f692b0b0000006d59bf550000001082efae00001ef3c69bad9400000162a0ce9c0000002c9c2fc540000016228b141000000288aa595c00000099ee925d0000002e781f878000530716467e10000f2b49b8e8d8000000d8aa367d00000021290b0340000008c70247b00000021fb07360000000b7e61b410000002b28061b80000013b280c5e⟩,
  ⟨10000305697,104480,27,0x1312d797f00000020c8578c00000023365594c000000554b53f74000000abab4f8400000028bc50f1800057f30e32a0100000055ab4a428000000e26d26ab0000005bd949364000000982102de0000d90299be4840000081bf0f2e50000006b4abb210000000a22ae59d0000005889b848800000222b2da88000001b719b0ae40000008c66c0540000002a8ba95ec0000017c308b7c000006503c225680000009c2486ce00000027eb1d8d4000000a36c62930000003ce9177ac000001186a5583⟩,
  ⟨10000365757,104480,24,0x8f79e5ef80000016ca196d200000055aadf73c000000902f72ad0000005abb5c7d40000007f656e23000000596ace91400000081e531a9000001dff9c8934000001ffa71e190000004e3846398000000c4630df60000004d1a3f870000000dee0f9cd00a80b0c9c3a60800000eebaae53600000035ca3684c00000081ec8fd000000033cca3898000000f9e889fd00021908f814a5c000000926e491000000040a911238000001046240b4⟩,
  ⟨10000405027,104480,28,0x7a1a64fe80000017ba18e6b00000095c8d7f840003cd29a75eed0000006ff8d73b4000001dda338c7000000267842c500000018b6306ed0000004109be7ac000000d9a0f425000210ef6ab7798000000b2aada130000004a4933420000000b7eac79e0000002e4c30fcc000000da6e95d1000000428825510000002ffee63f0000000639a984a000001bf56259f700000022ac956f8000000a52c44d2000000384b8dc740000008d2835fb00000134088989c000001652020c10000005cc8067a8000000b1ea0f68⟩,
  ⟨10000435057,104480,34,0x350ae5f840000010be7942a00019c74cb649e00000010b2d8dfc000000491b60cac000005e52169150000002609d5ae00000009fe7566b0000003118d3fdc00000567ad3fa4000000509a4ea60000001292137a20000002caa4da5c000000c8e910c700000081ccc21dc0000013ee9024a0000002d5a3dfc4000001f424f43a00000095fcbae04000000f92ce62a000000807bb8498000000b9e4d709000000266c302bc000001b0b0b1e400000020792a604000000ee62a37e000000807823b80000000d432808e0000002f381de7c000000d3a4583a00000076a891158000009f76440be000000e9ca87fe40000018e621784⟩,
  ⟨10000465087,104480,35,0x1462192d900000026a8debc0000001e2e562f5000000258c5439c0000013ee3493e00000094784c738000000e963288d0000013569c4a840000132627100800000047783d214000000df6ae8d50000006f3cb918c000000c928e2610008562b4ab85c80000043e32d2f1000000a0d8b2bb0000000baa4c1de00000028daae8ec000001472ab7e40000004e38ab29c000000fd6c858c000000c1ab9bbb8000c0e2ae46b0d000000420c99994000000e27061b1000000ebec98630000001fa285d9900000027fb12bf0000000d9aa2fd000011bf7680b22c00000313a026e1000000389885b9c00000207a213bb0000004f788483c0000018da408a7⟩,
  ⟨10000074697,104481,25,0xd8a78a100000002819df89c00000255e17092000000879c56d14000008fbb14af60000001fa85180000000117b345ce0000003a28513a8000000982b25cb000000434bc95c800002fbe2918790000002bba3e3dc00000184a0f8be00000027f9b9e80000001d0ec8fd10000003a78a1cd400040e72ea85a10000004eca9fba800000101ec5cd0000000641a1222c0000011f2242c70000001fa9902100000007ea03ce10000009fcc86bb800000084a60fe2⟩,
  ⟨10000104727,104481,30,0x5cd960e940000017ea57e2700000032aad962400000138f33d9200000040a94f148000001f66539810000004ec8ccc78000000b7e729b60000002c9ac8ad8000000b9e518a40000011e29c2a5c0000009823062100000028bb393b80000015260dbc100000053d8b009000058e9b62b5ba00000059fc2c8e80000015e60a0a200014efb382766c0000058af096f200000028ba23fa0000007802481af0000002ccc1fa3007849b9d6876d20000002e59136fc0000007e2239950000003fba0d45c000000b9e01bdf00000062db030c8000002842a08ed⟩,
  ⟨10000194817,104480,28,0x4c49e4c040000009261865a0000003158602380000015e71800400000020d9dfe940000015ca33b960000074c78c8fb80000062ba523b600000b8dc948a7000000eabe110cb0000003bc94289000000153eb07fd0000002e4838228000004ea64e01d00000028d937fc8000000aee0deda0000005ae8b5c780000021764c10400000022aa2b21800000152e290de0000008cd92413c000000a22c8e610000008b49a06c0000000eaa43dd5000000323b8e0980000011ba02ed400000020380902800000941e41fe8⟩,
  ⟨10000224847,104480,31,0x228e7953c0000006d5ce1c0c000000c929821900000022e8e0780000003346d7dc900000036f8da36c000000eda968c8000000207ad9e340000015b2d622b0000004298d8570000000c7b350f50001a654794cfc400000131e132420000085388c96300000026da11e4c000001332c46a5800001431b114b000000055e8363e8000000fdb0c13300000037ec2a74c000001a3ee9fc9000001c4cca17c0000000ee6670110002044afa1a0440000011c2264dc0000003a58193000000014ce0579700000052ba15e34000001be6254fc000002030a0f720000000cff23a0d⟩,
  ⟨10000344967,104480,27,0x1042386d700000023485fc5000000373ad7f06000000329a5ccd80000008fe3666b000000878ad5f24000000a2a5420b0000003298cb2b0000003ffeb27a10000010af8c3ca4000003c4a2f0a200000072583b65c000000f6a4e2080000002858b616c0000012be0c86f000000284830608000001e0f097010000002048a3e84000000886e7dd000000022e8191d00000020a2e5e580000004b5915ff0000000fa6c52c30000002df893ad800000443602e8b000000c26a078640000008fe41226⟩
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem checked1_168 : CheckedRows 100000000000 510510 10000000000 63338216280 xs1 rows1_168 :=
  checkedRows_sound (w := 104481) xpos1 rule1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def rows1_192 : List Row := [
  ⟨10000412167,104480,30,0x251ce5e240000011eaf95fb0000004829641e400000142618cfc0000003b6ae21f800000084e1846b0000004d1be022400000084e979ba000000254c5a2fc000000de336289000000366b570f4000000812f5323000000231a53a200004e03e274ddd000000407cd1ca4000000d8a722ee0000002dfa3b0180002f51372e8da000000389a3293c0000011f2498950000008939a578400000085a89581000000588a1ed20088f73adb2544d00000048ec948a40000008ba44d7d0001262ae81235c000b799828453f000002670c874ec000001fdec1324⟩,
  ⟨10000442197,104480,23,0x160db0679669000000270ae439c00000d162f90c60000c4f0ea5a300000002272b64f6000000207c576d8000000b2a125030000002c78b9ee000070dbe30dcd5000000893c320900000021268c3d400000035c82f17000000269f2a748000000207ba509800000098e46c0700000051e89a778000000832058170000004d481547c000000b4e042e7000000441b0ae70000000892a23d7000000393a06b500000026ba20776⟩,
  ⟨10000472227,104480,21,0x88a5812b00018f7bcb5cdd4000000aca15db70000003aa9d665c0003cb97a7533700000045fa4eeb8000000c92b3a4f0000002c0bba0500000053426c76d0000003f682e5bc00000167e6b2b600000020da20a5000000084a0780100000020781b41c000000952e6abb0000003e7a8cb18001727bba61da500000096f90291c0000009fa2068600000050fa80e4c000000bce202d5⟩,
  ⟨10000081837,104481,35,0x8bad7aa6000000c1d85aa08000000df6367b9000000216957ddc000787042b308b000000306ac8cac000000eae10b0e0000002cf8c1c000000016a2302c90001b94c883c054000000aba0ee820000002d993a28000071f4a6ae4030000002d3ab84c8000000982ed0ef000000c60a2a80400000084b2a1240000003428a66200003c225a493300000009aeba25ac000000e6ee75e60001691b28997b0000000d462657800000036c896f54000000da6a57eb000000474914868000000b1e25150000000545b101b8000000edb23ffb000000588c0c1540000015db2289500000058ab8588c0000014c200840000000cadb81c7000000131320253⟩,
  ⟨10000111867,104481,19,0x5517fe194e300000038985e8a000000152617402000000224a5b900000000a06143620000006369cd6c4000000902d250500000022a846954000000926d10d10000001fd842618000460aeaacb37000000d928b1d580000020566b61e0000002c9baaad4000000c8e078cc000124103c1b8c0000000db30697d0000008c1b1582c000001d36c0bc6⟩,
  ⟨10000201957,104480,35,0x12aa78aa40000004cdbe23a0000000ec317d800000001f88ddfe40000010ba1718300000037bbdc39000d949a7ab6a2100000134dc587fc000002e83359930000004928d30e8000000a163413d000000324a4e08c00000120af3422000000ca4a4b730000000982120550000b47d48472e4000000ee6314dc00000116da4446800000085b0f6f10000001fd8b8c840000026d20c9d90000003b98b0bac000000a4ecbf5400000026382660c0007f7b12295a800000022eaa2b38001e2f21ea7d8400000032689e6b0000000ec206c2f0000004d6919da4000000dee44f8200000053a990e4000000104f0341e000000ac7986d1400000107e21a96⟩,
  ⟨10000231987,104480,38,0x38fce19f00000010a237c3400000025e95c5c80000010d255cd30000003428549a8000000a1713d8f000000477acde34000000aa31315400000053094066800000192a0f8d0000000b1ccbb3d4000000c926ea1400000827c8ba6040000009aaad6680001af6a88b548c0000015568d4e00000009ceca8d7c00000101e29e4a0000004aa825abc000001292e959d00000027e89e054000001606275e000000049aa997d4000d4e29245c620000011ac893b88000816a16645ed000000e70b91750000001b1a83903000000213a8de30000003d1e2340f0000003a288ad5c000000b030206b00000041f9869d00006546b2414fc000000530c025280000014ce80411000000323b004d4000000c7a80063⟩,
  ⟨10000352107,104480,41,0x1462594430000004f7c61b9400000147a55ed500000053094744c0000008aa7168a0000001fdc438440000031360fe260000002ed93a65c000000c3e8e2890000009eacb7e20000001c42cd1d200000056cab469c0000009822b5430000002889ab65c000000a36ea327000001bf882790c000000d3a89a2e000000a389a5434000000916291510000003a2c2315400000138e48a0c00000055aa21b38000000aa20851100000160bb1f2d80000011962712d0000004aa9970b00000012e2859f20000002938140e8000001db664e4d0000002e5a117d0001cd7f9e040380000011fc90ea88000000e9683868000100644c0b43000000104e217d90000003aa884de000000081ec1105000000240b8085000000123a0010b000000414880214000000e4e20083⟩,
  ⟨10000391377,104480,27,0x10a2376ef00000042cadce60000000dee3667e00000025ead5ee00000076a6b57650000002fdad3d58000000dfaf3de4000000555849a88000000dbf31d2a000000254838cec0000008c62dfc300000041f93745c0000010be4d9570000002d9a32508000001a42c9a810000004959264f00000011bac95a700000028b9a3174000001d3727bec00000035d81c37400039b78ea62d9000000c638108940000008c6241d7000000317b8fc880000012ee830c700000036f805cb00000010be60d0d⟩,
  ⟨10000451437,104480,29,0x91618a640006fcbeba5d31c000c2a026f6e5d0000003f585a5440000008d2b59cd0000003668cf80400000129e53a68000000332849f48000000e26f1c670000001facbf58000000162a0f49000000024993b02400000b63e2e63d00000037bab89d40000010a2aa9f3000000c1ba2990c000000f92889600000040058a1d2400000365e6827f00000028ba1dae800000261a465710000003e69938dc000596c7204c700000002e581212000000162b22f3300000028d8066b0000000d46018fe0001277b7885ec0000000b1e00eee⟩,
  ⟨10000481467,104480,32,0x39b8645000000007fa16c350000004709d99ac000000b5a765a300000037da58a600000010e3161d40000002cfc5805c0000012861564700000049a8d5604000000aa2b400c00000049184d62c000000fee128d40000002849c78600000008ba10a060000003e4bc02b4000000f3e6e97400000039b939b7c000000b3e2e5e8000000567bb65a0000000dbe2a90d0000006058295cc0000016aec9985000000362aa63a40000012aa28020000000531b1e230000000acae67390000005108174900000011de6596a000000e09a884b000000496a016cd0000002d3b0420400000bf3200e94⟩,
  ⟨10000000987,104481,29,0x7ea5830c0000005679d9c380004c8fbef4bed0002a42f284fe24000010e3e13dce000000281847d94000000b661162c000000c2aa3ec4400000101e2d3d2000000213934bfc000003592cd0430000003b6a328680000009468a3ac0000003a2ca73b44b8d516828992d0000003da9a3d44000000b56881670000004af89fd4c00000599e0721200011747d99c4b8000001d3686c3b0000002bbb99e00000000a22c63e6000000254914bb00000007faa32c0000000429b8aa0c000000f86a1de7000000317c83d7000000214a20f2b⟩,
  ⟨10000121107,104481,32,0x128386458c0000011eaf90f5000000441be2a980000040a297221000000366a574c40007ec436327e900000032d8c1744000001463101f100000043883bb7c0002b5b4ace93900000046e8b8b38000000eae6d21d0000006fe83196400000101e2c1550000002ca8ae2f00000009aa0ad5e000001f6bc2aff800000503e8a5c700000036f8a5d140000038e66944c0000003cfa9e4d8000001472671a30000003e799bd9400000081ec6af4000000438898150000000962850e400000041f8915fc000003e1e235d700000097e80d440000000c5621268000000794c809580000013eee0242⟩,
  ⟨10000151137,104480,37,0x2b432ab87590000003b0be0dbc000001af257cbe00000056095d90c000000c567676700000044f8d56f8000000aeed47a70000003209cb534000003fa6d2c0b000000a1da49b0800000129f1246c000000c6cc486c000000153251e4e000001997a47558000000b3e90f4400000032d8c2638000000892d05130000002e79c0ae4001b0837e0f95f0000005548bab4c0000012d60deda0000004079b2380000001a42cab7f0000005798a93b4000000aeee832500000029499e294000000bce078310000002d391d9fc000001472a6c6600000033cb193a4000001582a64b500022d4a4911168000000c0e82659000000477c06140000000c9a212c00000005608029280000007e20004c⟩,
  ⟨10000241227,104480,27,0xb3f39524000000326a61364000000caa57b0e0000004348ddb18000001606769890000003418cc42c0000009d6d199a0000073a3bc1c58000001336b03660000003a7bc00d40000017ea6f3540000004108b72f80000015326ba3800000055e92bc5c000000ea329ae700000042e92539000000107e494d1000000369c24ffc000000a2248a6200000020399946c000000c5e45f160000002ae912e38000004c76449f0000000a22911a5c000000892642710000003c6b0d7640000011df227d3⟩,
  ⟨10000271257,104480,26,0x39385fff800000105315e65000000834957234000000dbe74fbc0000005b7951580000000f16125770000002b293eb040000013b32ee770000002ea9b9f58000000f9a4dfbf00019e0b39b461400000184aec14f00000077792d6780000012b2caff40000008d0a28f1800024a2ce09d5d000000413b262880000010a26951200000046d822f080000013eee7cc4000000270c1ef200000013fb2505d000000212b13e2800000087ea1f100000002f9a078640000009c200e74⟩,
  ⟨10000430647,104480,22,0x2c09e25980000013d6163a8000000216bd7e9c00000d52613b8b000000495bca89c000000c92929e30000002d9cca6a000000165a32069000000297cc46800000011d27005e0000002ccbbf4cc000000c5e2dbed0000002c9b35cd000000098e6cf4f0000027578990180000010bac5c270000003a290d3380000035ae22f5a000000eeda09c6000000099ec1f65000000251882970000000f92e0377⟩,
  ⟨10000490707,104480,25,0x5573197fd0000003c5a6585c000001f2a59493000000524963c50000001b6ef72d100000047ca52cb0000000b26549950000006febc7fc0000001187313ea0000004919424f40000009d6efbe6000000234b3b5a4000001c426ec4800000020c8b882400000157a4d9a70000008ebb314f8000000cf22bb1700000028ba2c8f40000007e28766b0000002ae99b4000005e1c3e45d1c00000022ab93984000010412c3e9b00000058a907dd0000000c8301013⟩,
  ⟨10000010227,104481,25,0x19e23975300000053da5edb0000001fd2374ca0000003a5ad57940000016ba9546e000000249a4ffb8000000c56934b800000537894bf78000000bf632b38000000234c47e00000000df6711ea00000058a83ad28000001346ede1c0000003fb9b7390000000a2e0d55e00000037db35384000000b9e6b9140000005379a88ec00000124a09c5100000020da17b1000000088622c6400000046d98a5d40000013ea8142100000184288278400000197320221⟩,
  ⟨10000040257,104481,26,0x2169e194c000001f46579a20000007d08dc1c0000000b4e76fe30000004a79545cc000001a7e350ab00000021fad1fb4000001516b44080000003249d0d68000000eaa31714000000251cc2ea40000017baaf4010000001f8b3a2140000007ea8e5dd0000002459b34280000009828c5ba00014d06b9affe80000033526b07a0000003dd9a7a6000000147a489af0000004119a1440000000ca6070f90000003f6a1872c00000217604988000001fdfc04be40000010e2a0b85⟩,
  ⟨10000160377,104480,18,0x41f96378400000b63ef8ba60000005bd8625b8000000e1317b2b0000002d69541ac00000162214dd6000000414ac60f40000011ba2db4e0000002d5ab5a30000004f5e295f100000028aba07d0000000db2c6fd80000004fa81bc64000000d5ae624900000042ca9270c0000008aa43f4f00000051eb0e5b4000000df62088d⟩,
  ⟨10000190407,104480,31,0x138e18cb000000037dbd9244000000f3f35af4000000227850fac0000010a2934700000002278ccf3c000000baa131010000005fa9c7cd4000000ec2b1de90000008f38c37940000007e3300640000004a493f0e0000001c122e5a90000004fa83702800000552eed4d80000007949b49bc000000c46ace250000004bbca9a3000000336289bd20000003849a619c000000a1688a07000000438b21f100000013d6e85d600000023191ea8c00000107e4786c0000002e5c9e104000000c5e66144000001f64b17ba0000000aae459fe0000d218f99134c0000021e682534⟩,
  ⟨10000280497,104480,32,0x3429650f400000245237c6a0000003cfc58488000001052347d0000000567a498b0000000a3651b360000004a69c69480000015ceb192c00000053acc56980000008373129d0000002c9a443a4000000da6100f1000000251b3cc00000000e4f2f1ae0000004f5abb3cc0000007e24ceed000005bc8baffd8000000ef30b99400000046e8a87d0000000e2607ab70000002e481d9880000012aa270e20000004c48194f4000001552a64f20001a1dfa9174fc000000d726572a000000207995278000a3acea23cc60000002c0c8cfc4000000b9f033640000002278887540000011ba21424⟩,
  ⟨10000310527,104480,28,0x294861754000005cdeb8175000000fc8cdf2a000000085a968a30000003cfa59e580000012b2340e50000003b6c4e5d0000006cdb139150000002dfc4e07c000000f6acdd3e0000004a7934314000000c920c6ac0000002bbaaa8e0000000b9ee9ee40000003418245b8000000b4e0802200000103499af40000002387057500000002d98118f4000001532241a700000036ca0a9d8000001442223390000006d1c885d800000110641b880001e3de58852840000009ff20fa00000004979032f00000009aa80531⟩
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem checked1_192 : CheckedRows 100000000000 510510 10000000000 63338216280 xs1 rows1_192 :=
  checkedRows_sound (w := 104481) xpos1 rule1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def rows1_216 : List Row := [
  ⟨10000402927,104480,38,0x54bae5c00000001066f948b0000002678608340000052ba57f7800000023fa5f2e400000133737c7e0000002818dc68400000093ab6b480000003509d80f800000099e75df6000000e279d76a800000138e15b50000000317cd58c4000000db274a340000009e19d28480000007fb3437400000028da4e24c00000087e531f90000002319cc36c00000093ad20c00000003abac6214000000b96b13a60000020859c3e340000023a29048f00000029383da000000013c60f47f0000003c68b8cec0000018da0c75f0000004d4a2c88400088a2eea9fe0000000266a21f480000082660863b000001197a19b8000000093ac639b0000009148152f0000001196426990000002fd808898000000c5e418b7⟩,
  ⟨10000432957,104480,24,0x362b638780000011de578bd000000320859794000000bce954430000002cc8550f4000001c3ad5215000000ab2ad26c8000000b6653c8300000027e84ec4c00000224e119fa0000004109c280c000000b3eef2ab000000438834538000000d42cb95e0000001fa82b55c000000a064970f000000288b24dc400000852e463ff00000053ab163b800000083665448000196c7698d5380004dbe6ac27a7000000842985c20000001d2a20f59⟩,
  ⟨10000042567,104481,25,0xec338bc50000004619e22f8000002f66966ae0000107a68d4e94000000a36d48a80000056788517a80000010a2b0d86000000bbb9c262400000115a706ca00000231e8be76c0000009aa2dec800015e16ba33f5400000129eecac9000000477a2ca1c000000a2e8ac76000000222ca50a4000313aa228f0b0000004288a067c00000087e63f0800000045290f82c000000caae383800000028bb8d560000000836032b90000004afb0afd40000008d261d56⟩,
  ⟨10000072597,104481,41,0x14eb19495000000792a64f64000000dee191f6000000441be3e780000023a3185a3000000761cde2ec00008db1a9747c000042d959dc578000002d8736f0800000051cc5a8c0000000b9f16462000000524b53050000000962b4968000000227bcf39c000000aae139f1000000284a4e36400000328ad379b00000041fbb9ed40000014f70e6cf0000003e99b95440000015824e3d80000005918b8c64000000ea20e1580000004e38360bc0000010b2cd3850000008648b1e40000001966eabe90000003c58254a40000012b2a74fd0000002d3b9cf440000015b3272ed0000002d6b99240000000acaa618500000040a897cbc00000144324b4600000024080acb4000000f76427ea00000043888781400000134660be50000001f8c81de8000000fc2e004a⟩,
  ⟨10000162687,104480,44,0x384ce388c000000952385880000001fac615f8000001607382430000002519dee74000001516177cd00000028dcd55280000011de5547b00000027585062c0000013c65407b000000a26a4fdb4000000db272d340001885b084985400000155630d99000000410c42d000000056d2906d00000004fe8ba4340000008c6ee54000000042e83642c0002bcaf64c6270001c857f9af7f00000011de6b4a700000049aa290dc000767882c9f890000a6a5dba7750000000d3aa9cf00000003788a2a1000000156a48a020000004f1b9ffa800000100a475ab00000054f89c820000000e4e671cd00000027f999abc000003a372623b000000203915e7c00002765e0554f0000003b98945d800000098e84ea90000004f788d04400000131f0306200000058190b0cc00000123a224790001b50b1a061d40003338de80a5a⟩,
  ⟨10000192717,104480,17,0xfd618d780000003c68e21d8000000b963714e0000002ab85c12000000259a54545000000554ac7788000000c9a8fc3a0000002349bcc640000042b72c81e0000fd2c8829eec00000104e86d6e00000026ac1aa44000000946c4461000000356b904f40000014fea25d20000004fec087f0000000dfa81d8c⟩,
  ⟨10000312837,104480,51,0x94698f8e0000001fd962ba8000000c4697eda000000285cdf36c0000034fad7bbe0000004bba59bbc000000fdab5e2400000075cbd66dc00000094635224000000533bd1d20000004fa23457700000031ead14840000011ea543680000005608504e80000026f6b3ce40000004fbacd5bc000000946d33940000004118cbde80000015e252f42000000cc0cc7f000004d7f1631f3e00000030bc460c0000000b7e11104000000213a40cd40000019eef028200000021f8bf538000000c56aed4600000032083b1fc000000d06ecf58000000317b337e00000051b60c0ee0000003e9829a88000000b5a4a63f00000028d9a891c001dfc8c689b92000000617c269380000016aea928c0000001fea9d18800faca642660850000004ac9154cc000000a0624bb50000003f6911aac0000007fb02d5b000226c8e80a8fc000000f76226c7000000224c83ce000000167e20ef80000007f4b824e0000000c56608460000002c0881cdc0000016a20014b⟩,
  ⟨10000372897,104480,27,0x1d49baa3913100000278c8e2c9800000095257bac00000033295ca4c0000009ab162fd0000002a8b563f0000000caa93f070000004919cee080000014f6334fc00000022a84cf2c000000fc21335900000047a9c9d700000007f67052e0000004b8b3e98800000084e6e44300000830f8b8680000002e468c5e700000083c8a617c0000007eb2679e000000c1bb98ba8000000d9a85d68000000a3a89564c000000e9664e5b0000007a7b06b0c000000f9a219f100000022eb05cfc00000097a6084b⟩,
  ⟨10000435267,104480,30,0x428a62b5800000269e7795b0000002e595964c0000007ead62170000005738d2868000000a061495e0000002d6a5064c000001516b402a00000024eb4cd500000015e212efa00000037bcc20340000008fe301fe00000048393c9f00000008ba6d111000000554ab3dcc0000008fe0ae190000002139a83b0000001336297f1000002a29aa4534000000e6e075f2000001d6681a7b000000487a05e91000000482b168d000056318e4416100000105890fa540000014c22373c000000dacb8ace4000304f82429f2000000641c09b3c00000092660c68⟩,
  ⟨10000465297,104480,32,0x7d0b633e4000000f86386e300000024e95cdf00000019c63711e000000306c5b730000000a167623000000054c8d4bf000000097a14e14000000251a50c7c000000e3e130af00000049584b7e80000030ce128840000007389473cc0000008aa50fe40000009ffac335c000002f2a8ee45000000212c3b1540002fa6866e00f000000b699b1090000000c5e0b3f400000042caa92dc000001726696fa00000034e924698000000aee2845a0000002df91b9100000014de65a3b00000142488ad3400000117e41d540000004388071a00000015ca40251000000452a806e4000001426000a0⟩,
  ⟨10000044877,104481,21,0x886196cc000000461ad3ff800000212312d710000002609cb2bc000000f1b32bfe00000035c8409ac0000009d60d8600000002888b49740000015822d1f5000000c569af9e400000150a0a463000000293ca4840000002ffec7a0a000000aafc9b54c00000084a062840000004b5a14f28000000982047d90000020df90d6e0000000d0a6325100000029398b394000003182a0ac9⟩,
  ⟨10000074907,104481,33,0x14c69951f0000002a8864d74000000fa6b8ce200000023fb5d8cc000000cb676d880000002e7856d540000030e274cc9000000284b5284c0006193cad44c600000042ec4fc2000000113ed3178000000294c48dc4000000e4e51d14000000465945b800000019d6b0840000000245bbbd0000000081ece4d70000003b9835a6800000084e2c288000001c3882f0980000031ca4aacd00000042eca1e5c0007e9e668877900000054cba0c28000000cfe0759900000038f99c9340022a610b0710600000053ac974140000114bec56ef0000003aac9252c0000008aa421e30000002c7a06a680007979f6419be⟩,
  ⟨10000195027,104480,26,0x263adc8dc00000097af53bc00000033f9cca90000000f3e50b870000009f6ac1ab00000016a2af14900000023f9b6cd800059cc4a8b55e000001bf98ace5000000260e09f2a000000326aa64c0000009b626906e000000fd7aa36e0000001f4f271840000014f9c9b7cc0002eae7246b2600000033c81a3fc000000bce0684600000023f8997d00000008ab065c40000004bb89935c0000014c32609a00000029498d1c4000008432422e5000822207a06f4c000002e83215b4⟩,
  ⟨10000255087,104480,24,0x59f86494400000147a1849c0000001f8a5c5d4000000ca616b140008c9d9ec569f4000001906d3e19000000738b4ed240000011d2b37b000000027594bbd8000000926b145d0000003edcbac840000016f62e44b000000414a330c40000013decbfd10000003e9a2df10000003bae6a523000001131aa274c000000a1667c4a000000212918874000000f6a8578000000054ca12d88000000982c33090000005b2988e300000007f60029d⟩,
  ⟨10000285117,104480,16,0x27f8650300000015b2589660000010589de1840000010b213659000203003942a98000000d3b2d53c0000002708b51f80000007f6cc8a10000051eabaacc40000016de4a2c500000024eaa553000000135267e82000000465998858000000a2a454e00000003eda03de400000138e407cd⟩,
  ⟨10000315147,104480,32,0x615c68657d400000129ad7e88000138f1aa5b2ec0000020f61667a000000320a5667827758d99eb400d0000010eb84da94000000916333eb0000003c584197c00000093a4e29300000140f935ea80000014de0c851000000777b312bc000000df64be58000002db392808c000001816a98ba00000027e89d5ac000001a3e273fa000000549a970f00000018bea546300000037d813ea0000000aaee48a50000004bb890dbc000000d3a43eca000000350b8d3e0000000982830e40000004af80b4f800000abda62469000000636805d8c00003693a21456000000675b836cc0000008fe40190⟩,
  ⟨10000437577,104480,30,0x2ab8e0e840000019c657009000002d72bd3b0c0009ac7f65429d00000022ac4b1e00023ffa0231cc600000071dbc6d500000010e23059a0000003789410a000000098e0fb430000016e9cba830000000ea20de6500000037ba32a4c00000941e2b74500000020382cbc0000000fd66ab2c0000003789a7de8000000b2aa9d4d0000002889a60fc0000007f64928a000002051a1f620000001ba64774c000000303b18a780000015e204d9d00000033298d7a40000008d302f1d0000002d680ab18000a34c9ee152f0000002ae9844f800000252ee077a⟩,
  ⟨10000467607,104480,27,0xacaf90820000003aaa62c68000000952178f200000028585d4740000009fb16c4d00012fb28851cd8000000b4e14666000003cfb8ceddc000000cfed3024000000549a48b200000020e631b770000008fa943b4c0000016370ea1c00000169dc395200000016470e4bc00000030f937620000000b92adaa3000000659ab43300000016ca8be4c0000004f7baebcc000000ea22ba5000000042fc2cb9000000157a0af860000004c29a71940000009d70884100000026690bb0400000129ae23c2⟩,
  ⟨10000077217,104481,32,0xcda96424400001222638eff0000002889e2ef0000000ef2183c10000005949daf0400000097a5697e0000005ee9d8d7000000107f338dd0000007109ca41400000080e904710000ed3fec350c000000084acd06f0000001fa833e18000000d42cc9de00000042f9b1f2c0000008362c452000001334aaf8e8000000902ab3a400000028a8a9a3400000155248def0000002d981ee48000000902a5e1100000031e9128b0000002386243160000004b891048c0002ddeb6a310800000090fa8a34c0000015e241ce20003173a2a065f800000156a00b8d0000004958022c00000018820014f⟩,
  ⟨10000137277,104480,21,0x1492392b900000089cb610fc00000155255afc00000098c955290000000e9ed43d3000000207a49d50000001292b20c000000081eac5b14000005cb690ef9000000320bbd12400000100a0ea1a00000039b938ed4000000fa70ad5a000000bdfb28848000008c06c83b2000000c99b20c000000008fe47817000001302997ce000000129a04e8e00000065ab89a640000008c601743⟩,
  ⟨10000167307,104480,29,0x1346b92e5000000293958cc0000000c82354b700000023f954a300000008131496600000035ca51df40000016f65352300000041fac84c40000011de31e1600000037b846cb800000416291140000000878a3f9fc000000caa2edff0000002f3935d74000000d730d075000000366bb2a64000000d768b0b700000058ac27abc0005642f228beb000184fb0aa21a4000000d5b08007000000b6189f7ac00000360b07ab80000004a7897510000000ca603d6f00000054990f02c000000e6e62153000000285987eac0000011b620157⟩,
  ⟨10000197337,104480,24,0x2cace1f10000000e8a780c500000051c857444000019d6e3453c0000006088512280000007f63375e000000572bcd240000000d46b2b3200000033f9cabe0000000cf3326b400000034ebc702800000098eb15380000004b88c43740004136c70f03700000042f8363780000052228d681000000378b2ae9800000125e896d1000002a83b24be000000081288af10005ed090a9b7b8000001b7a063ca00000056788e4a800036e26aa06de⟩,
  ⟨10000317457,104480,22,0x303b659780000016ca57c3e00000041995dcc800000083235ed2000000885b4d44c0000012eeb30c1000000258a49174000000836d23ba000003dc5c4888c00001001671ffc00000064eac3db80000013d690f380000014f6bc3228000000fef100720000002df9300fc00000146209665000000560c91f94000000f1642eba0000004cd9853a000000659e00ab400000035ca02958000001ea660a42⟩,
  ⟨10000347487,104480,27,0x3442f86f000000027ebe02700008c0d863607b0000003848d7c4400000131215e3b0000ae7a7854298000000e961469f000000389b5173800000113ed3e4d00000037e8cd7f40000044573318b0000002f9b42560000001c7730631000000285a3bd1800000124a6df2f0000003a8a312640000008c72b4b40000005ae9acd74000000d432a86e000361bcc9a7f6800000123a4989b00000033fa1672c000000d760519e00000042c81067c0000043ae2345100000064ec876a4000000d0a203e0⟩
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem checked1_216 : CheckedRows 100000000000 510510 10000000000 63338216280 xs1 rows1_216 :=
  checkedRows_sound (w := 104481) xpos1 rule1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def rows1_240 : List Row := [
  ⟨10000477057,104480,35,0x3a7ed900c0000003e7cd8f440000017c23586600000072c9d58d800000130ad55910000004f79d5240000000d429359c00000022784ccf000000104232ec900000053d8c936c000000963123ec00000020c846238000000e9630be20001865b79bfdbc000000b970f4c9000000429a3a91c0000008870e67e000000f24b38d5c0000008866bb270000004fb92b2e80000010e20a538000000285b27740000000f92c94ef000000329821c14000b8911e2831e000000e2291fe240000011ba07854000000216a1d034000000a5206c5000000036c9935400000008c62263b0000004618860e000000099f011a7000000411b82478000001b8ea027f⟩,
  ⟨10000026607,104481,29,0x88ab8d9d0000002f3be1bec0000008ba1795d0000005308dcb2c000000952b63b1000000470ad860000000259ad4a970000001fa9508a40000014def328a0000003e184c29c0006e9daa11363000008fb19c4af00000023f6707de0000002c79b7bf0000001ce28d9da000000203cb3a20000000a2a0c31b00000036f92a3380000008870a5510000002c08249d0000002cd28789700000034ea1a7c4000001106053ec000000245b10260000000b92a3faa0000002a8a07c980000010b221bbc0000e820b982108000000cca2031a⟩,
  ⟨10000056637,104481,23,0x952993e100000054b945f9800000098ecf912000203d4ebbe3b40007f58f24f4050000005a8bbc3a000000101e0e6960000004618b80c8000001b1a0dbdb00000035c93478c000000aee4c89a0000003a592d9c800000098e69c8600000118589b9fc000000902c5f0000000057699510c000000dbe44eac00000036cb91a18000000a2e429db0000b51ac90a5c000000157b026bb0000002ea906500000001b6ee1754⟩,
  ⟨10000086667,104481,26,0x4959e578c00000130a1957a000000537865068000000bf6f718e00000022495be9400000120a551170000009a7852cc0000001e8e349570000008a3cd0c74000000a129428b0000003a89cf5b0000001462301db0000004a78ba3b40000013c68d36e0000003ab92818000000128668665000000483ca093c000489682678da000001c9289dbe40000016228618e0000008d0a172480000012e3041260000002bb905a0c00031aafae0de6000002de4983524000000c5e203ab⟩,
  ⟨10000206787,104480,23,0x8361961e00000042f9652f800000275e191300001304fcce322800000153e77f9c0000004aacdc6b4000002192169e300000028494f7cc0000088df1313c0000003568bd86c000000dbe4ef890000002e4ab73880000087ce4d93a0000004f7bafec8000000bf6ebf8c0000003c5aae8ac0000007e22adc70001660a0a1f9280000014722556b00000053780ca580000007ea6311a0000002c9c8753c000001a0280702⟩,
  ⟨10000236817,104480,22,0x4b8be1fd800000147b36c6b000000428a55cdc0000007e314f7a000000cc0a530a800000234333d1c000000b3a9c96280000012565225a000000203ac7b740000016ba9103000000072b943618000000c224a3b800000034ea25f60000000a2a292ce000000389922da4000000fc327e2200000029781bfb00000012e326f270001a162480fc64000000b32228c60000002248896f0000000e9e40c84⟩,
  ⟨10000326907,104480,26,0x3249e530400000081eb80060000002bba502b40000014c612ab2000000434cca318000000812f126400000024e843c5c000000e12908bc000000315abd6d40000023ce6e23c0000002d59b877400000b9920d5de0000005ae8ad1900000008aa0aaf10000006d1b261f00000007e2a8efb0000002e8b9c540000000bb646993000000461a941b8000000eda84e43000000a19b1339000000714e23f2800000025188b7c400000210ec2d70000000858889b24000000f9a80617⟩,
  ⟨10000356937,104480,32,0x45f9e4168000000886785f600000027e9de044000000b1eb67460000004f7ad9a5c0000010a2f65720000008b19563980000021821408d0000002639cf09000000123a134620000003f084cbb80000014f6127360000002549472dc000000eda11c500000001fabc2e1c0000013ea301cd000000216a3c7440000040ca4d1c80000005248b0d3c0000010e2ab944000000212a275d8000b08292491b10000020e5823970000000a2ea893b00000035ca21238000000b33084840000016da9a01e800000157a273ef000003b34a1aba400000089ee4e560000005e7c8cbb8000001b6e0087b⟩,
  ⟨10000419307,104480,28,0x113fce541c000000b02774680000002f3c5d000000000cfe570b600000020dcda8ac000000b32162750000009a49581280000011f252a2700000050fac9d3c0000015ca11ff20000973aaa4790000000150a31bc90000010e09bd014000000d3a8edb200000024e83927000000084eabcf10000004838a9b70000000a4ee987900000143a9a34980000059d228b53000000317b9e3dc00000231a076bc00000037d994ec8000001442c4efb00000039b893410000000e8aa3c9d000000251a8bf280000018e6227de⟩,
  ⟨10000449337,104480,35,0xc56d974300000056c8e59e00000013b2793b1000000293961cb800000089e786f00001217048e0c48000001066381d1000001112ae006c000000f8737b6d00000022485ec5800000099a3776e0000002aeb5c90800000099a56dba0000002ed9d7874000001472354d800000049a8535e8000000e3e33bb40000005109cd27c000002c27313d40000005e583bd84000000b928c9f80000002978282ec000000bf6a90990000002a89a1118000000962477d60000005dc81d4bc0007c0492062a800008a89dc17be400000129e456bc00009bbd191207c00000150b02a360000005aeb87ab4000001106e105c00000054c8831a4000000bce40b4c⟩,
  ⟨10000479367,104480,28,0x3088e4b58000000db278d5300000023f96264800000130ad7d3d00000059fb5eb540000015569738f000222f63cd93ec00000089295ef60000004aa9ce5ac000513b66327380000004ac841b98000003b4a4f9fb00010f593ab8588000001ff70d7230000003e6b34b5c000000dbecc22b0000003b6a27840000000893089b500000099bc2241c000000d0648043000000acdb9f8280000007eac6ce60000003e7b179e800000089e249880000003b9910af8000001652c21ba0000016178843bc0000008bac1015⟩,
  ⟨10000088977,104481,26,0x2e2c18b635c000000326238b4800000069e86056400000101eb70b0000000224a5a63400000153275ddf0000005319d71680000026d211d41000000dc1ac6498000000e6e6caca0000002709b26dc000000da60b39b0000002679aa440000007886ea74800000046db269e4000000db248f230000003f58231d0000414c5207e20000000293a19450000001786c580800000034e89519000000085a0342b000000810a0afdc00000098e8229e00000022a80584400000120e80143⟩,
  ⟨10000119007,104481,33,0xa22992a000000027096167c000000b3217dca000000483a5ef8400000094655f200000018b0b540240000027be34641000000249cd0af80000011b613561000001ff4a49354000000983317e900000021f83a29800000162a6e6b400000020c937c5c00000093a4de480000003ce9b4c44000000a52cd2e2000001e9f932b08000000d9a8bf7e000000407929b54000afcf2e6a5aa00000028bba8dfc00000430aa9a900000003248a6364000000eaec834900000040789bfa8000000e9e664870000003aab9902c000000fd7030cf0000013cec0a260000ae7bc2820fe000000212906f2400000113720398⟩,
  ⟨10000209097,104480,35,0x2d46b239670000000b76b60ba0000009c9e3556c000002592bd2030000000f1a13e090000003179cf4f8000000d72734d30000007b58cc4c4000000eaa522c40000003248471080000179aa317ac000000227c42e38162379b5ef01ff00000023fab60840016d1e720d0710000010fabb1518000000c9b0aee00000003c692b1a8000000f9acac4c0000002b28290bc000000c828a1e2000000491ba7ba400000102a67eed0000001fe89f508000001da20757f00000027e8979f400069c65684fb9000000323893448000000c2ea430d00000045fb901b000000147a423a40001f4f85a86ca40004be7168136c000000281881c80000000b7e0033a⟩,
  ⟨10000239127,104480,32,0x620c65cdc00000487a989ce000000323960458000001f46b7c9800000032485b36c000000c5695be10000008d0ad206400059bd4ed3e5c00000037bacdd7400000389e7353f0000003f58485fc000000ccad1c4200000036c941fe8000000f3a2fa280000002e7bbe8540000027daaf7ac00000063bb3b898000000c2ead8ca0000003b6bb30b00000013472c5d6000000266bb037000000088a2b33c00000053f82c338000000eaa2884f000000326aa1b0c000000c566857b000002c0a81e67c00000117a0741400000039b811534000004162a403c00000030fc8c37c00000125e210ff⟩,
  ⟨10000359247,104480,30,0x2ea862bec000000e2738743000000414a5d32000000120e16b2a0000002e5b54b68000000c0e34d06000000be4a523d8000000e1274633000000270bc8f44000001c4e50f42000000f368c2dac000000a1270793000000858bbcd1c0000010424f17d000000288c3b2c40000016ae0d82f0000026738b540c000001582ead0700000035c82836c00000089ea9f95000000326c25f94000002f3e883350000008cd8a06b000000165b07d490000002ed89c8c8000000a1326eb900000031ea99fd0000000aee2483400000032688eabc000000fa7217c3⟩,
  ⟨10000481677,104480,26,0x65ac329daaec000000aeef645a0000008b7957914000000c7a358190001217dfc55490000000e6e952e700000036cb4e77c00000268ad377c0000009aea4b4f800000171a723b8000000441948e3400000201e120260000002dfcc751c0004e7dce10ce200000102f9315fc000000e8a2ae0b0001ee57c8237700000014de28ab30000002218a13a4000000a5e855c800000037b8944240000024530410d00000044fa89b80000000be621c760001e1c0b8064480000064d6e01ba⟩,
  ⟨10000001197,104481,21,0x7ea3966e0000006c5b5efd400000150b3648a00000058ab5264c00000089f13bd400000058d9cde440000023a25103a0000008a38c40a400000438e0fa9000000058aca98f800000153e8982300000033f924928000000f76e80a50000002e781b5180000014626671e00000025e8963a40000007fa4521e00000037e80e45000000165ac2fd70000004ac88bf0000000133621185⟩,
  ⟨10000091287,104481,24,0x204215a5ce5c0000010ba75c6d00000020d856f98000001246b4edf00000028abd13dc000000a2e33e12000000251c49b18000000a5eb249c00000056c8c8f700000014fe0f26500000021f9ab6d400000150a2a0fb000000245ba69f4000001bce694b4000000dc1b241dc000345482e76ab000000bd29961d8000003b4a04ef70000005bd88bdf8000551d76a2c190000003a8a0a1ac00032d5722274600000039b88870c00000104ea1462⟩,
  ⟨10000121317,104481,25,0x9d6f6b8500000262ac59d740000011bab62a000000075bc548480008d63b23419f00000022184e26c0000007ea32ae400000065ac455c4000000bce6f15f0000002759ba0b00000018e68e27a095336b22cb3f8c00000099eca7b6000000411ba39740003b3c1ea8e4f0000002c999f4d400000089245ef700000028db95968000000e3e8536e000000441c935a4000000b02a478e0000002348105ac00000117e0249b00000027f807594000000a36009a7⟩,
  ⟨10000241437,104480,20,0x281b5c048000005c0634fa800000092fac9ba40000011ba30b0100000028b9ba730000000d8a6e7830000004838391cc0000012e20e46200000036f935928000000fda4a28200000049ab26cd0000000d46e937a0000005a8c23eec0000010d26735b00000044f9195a0000000d9ac45f900000032a90addc0000049ee8259400000029480754c0000047de419b2⟩,
  ⟨10000301497,104480,19,0x10a3193f30000004828639bc0000015b3172740000218c68d61f803fe7c4f6d55de000000204a52200000000b92b2f860000003668c4df4000000fd66f648000000320a3b018000004c1e0e206000000608936c48000000b1e2c8090000003329aa6c4000206ddae97930000007a98a4b9c00000614628fdc00000028599a5f80000016a265f19⟩,
  ⟨10000331527,104480,35,0x658972387a90000007869e06300000014ce379480000002eaadad180000008aa15ebb00000055a853ca40000009fe54bbc00000028bad0e4c000000dee5413300002d84394b840000000ef2d22da0000006419c7d0400000241a713fe000000266ac3ddc000002692f03f10000006aab3ff600000019d62fbc20000003fbc3e060000000a2e0ed1b00000049abbb08c000000d5a2eafd000085ca6834c8000000120a4c12f00000024592cad4000009fb6c90380000001f891cd00000000b1e065d00000003418987a4000903d42059e40000052d4b152a8000000c2e8535500000027f81307c00000138e046d000000047aa0db0c000b6bbb280da3⟩,
  ⟨10000361557,104480,27,0x10a237cc60000009148dc338000000da6d5ffe0000002849537dc000004bb294d4400000381c9d227c000003e36d35f60000005ae83d414000001ddacda2e0000002128340cc00005fa5e2c8cf0000002fd92f3a800094bafb2b9e90000014b7aac4500000030fa0a9650000004f5922af0000003cdae86e80000004d691cd04000a41f030707800000020d899a1c000000f1685e58000000509816838000000cb7051e400000027088f63c00000085a8301b0000001fea0aacc000000a1200724⟩
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem checked1_240 : CheckedRows 100000000000 510510 10000000000 63338216280 xs1 rows1_240 :=
  checkedRows_sound (w := 104481) xpos1 rule1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def rows1_264 : List Row := [
  ⟨10000393897,104480,27,0xa2e1851c0000002c9be04dc0003097ca97301000000213a59a74000000c0e35d7f00000072c951b3c0000010821455b000000254bcf9c00000093ca73487000000578b47758000002457319a400000026a8c5fa00000019f63096d00000020d9bfd10000000d5a4fa71000000b5ec3c54400000088a0d05e0000003b99b1098000000ea22ab54000000275926aa4000001c9688fb00000004fab23ba0000000bb687a76000000851c11b500000012e2a3aaa000000495a0e89000000088ae365a⟩,
  ⟨10000483987,104480,22,0x28918e1860000000a071604600000025e951774000000d3a93c6d0000002858c9dd4000008da7122fb0000006129c1c18000000c9a8faef000000bbd9be798000000946ac37e0000006c3c2b184000000cf26a3cc00000040a89b1400000007eae5d5d000000474c10d24000000cfe63f4d0001a9321a0e108000000d42a2d690000004569092b00000014df2194c00020c91cb0615c00000212260c17⟩,
  ⟨10000003507,104481,29,0x1082396a8000001490a5fd7c0005787a63774b0000002ed85da9c000000d0a95ff1000000288a57bd00000012d6b3fee000000429cc7130000001b9271a530000004f59b83f800000243ecd69e0000003ed8b2cf8000000fb66b0e8000131baab28844000000be68922c0000005318237d4000007ccb28be50000003089217c0000000c8287d2000000053dc9cf50000000e6e2588b000001b47995548000002126241800000002bb88ca60000000baa4326d00013a29190b7a00000008c601ee3000000342885f00000000eaa20dec⟩,
  ⟨10000123627,104481,22,0x5099646b0000000feed89a00000002668e144c000000c7a1741e000000342cdaa5000000087f153ee0000011d6c53e0c000690502125a7000000588c3e3f40000011d2cf4db00000042ccb3ca8000000aae0b1b300000051c9ac5200000015ce4ad47000000996a220640000007f6a7d79000000a9589df60000000d0606510000000254a95f6400000385683ede00000536fb0e94000000107ea0797⟩,
  ⟨10000183687,104480,28,0x2ab95b3180004570b2165c20000003aa9545c8000000f9b33333000000567acb800000001082902400000002079bdf5c00000275e4db2700000028a8b490000000088a0cc9a0000003f0bafe44000000b92abd280000011a98aea5c000000d060b3f80000004e39aba900000009020abb80000011df9280dc000000f7628dee00133ac52aa0474000000a16274e100000035689b9c8000000c92a61de0000002aea91c28000000d9aa428c0000005b288cf7000062ca02625d600000042888902800000107f20495⟩,
  ⟨10000213717,104480,23,0x9ff18753000000573853b400000010d2538bc00007ab9e8cdbf00000008c63349f0000007ad9cc8100000008ff32a980000003c59ca46c00000288ab205c0000002679c74a800000153ed102d0000016d0a3f730000000ea20ee6600000028b9baf340000014926c8450000017a2b280bc00000168ee77190000004a189710c00000084ee536e000000672b11d5800000373a41c280000002f38851200000017132120c⟩,
  ⟨10000243747,104480,27,0x8ba791500000004199d8b980000009c255092000000d91bd31e800030e8c63401e0001192c1ac9a680000070cab1d470000002889c6818000000ec3314fe000000c8da43e7c000002b6a90db400000054083ed08000000c0e2eff1000000351bb594c000000e8a4c7dc000000878b2d34000000098ec9f7d0000004209272380000018c20934d00000024e89d41c0003693262654b000000957c930c8000000c0ea4805000000234b0d398000006b1f006b1000000636881764000000aba203df⟩,
  ⟨10000363867,104480,23,0x102a15e72000002148b532ac0000015b294ad90000c863aa4d2ec0000011d2704a70000002f38bda9c0000015e60f13c000001266c3c3080000011362e7ac00000306faafd7c000000836ab0a10000036398280e00000012aa08b84000000dac99f98c0000013eb26296000000234916ba4000000b56e55270000cfaa3b94eac000001bce24ecf00000027089369c000000c2323bf400000031e90dfb00000007f602094⟩,
  ⟨10000398517,104480,29,0xd76592c90000001fd95d1940000015e2173230000007dd85a1a0000001ed614c6c000000518ac3a640000010a210e130000001fa9c037c000000da6aff9a000001562b3e0100000045b66f46000000031e9bbb9c0000007e28e2dd0000008e2cae37c00000143eca78e000000f27ba8460000000b4e29d45000000576a24bf4000000c5e27ace0000007d699b41800001665ae5ae9000000231894458000000c0e63fa400000030f98d25c0000007eb22ea500000023180a82800000100a0275f000000285a88eec0000008ba421e1⟩,
  ⟨10000458577,104480,23,0xd4278dc900000090f9e355c000000a12f8b57000000216cddb80000001ff6d6cb7000540b3d854c7c000000aba3417e00000057684c29400000098f322e7000000258b3f0d8000000fd62f9460000004a7bb83b40000015caacef5000000326aac8f4000000e26088f300000271ec1f89c00000084a070ab00000037b918078000000a2aa5b9700000146cb919a400000097a845d80000003ed80a18000034d3c6e0964⟩,
  ⟨10000488607,104480,32,0x4b596421c000000aee188430000003a7ae0a2c000000a22d7671000001476c5a270000000f9ad539200000021fc536800000019ef1371b000000266c4d1e40000023eb329fd00000025ea482900000012aa317a80000008c19c4db400000143e0fc810000002e7c3ec34000000bb64e63500000051c9b1f68000000d426b7520000004f7bacb2c0000015028ac440000003509a73380000008d2a95d00000003f0ba14d0000000dbea83030000006f39a075000000104f0694200000034281536400000105264a390000005f49901500000013fb0370900000047a889214000001efe00c69⟩,
  ⟨10000008127,104481,36,0x3a8a649dc0000014f678cae00000131fa6313c00000165338aec0000347bb8e1c440000009d6985830000002eaae15ec0000011d217f400000004148df9640000012e2b78d0000000510cd97400000066fe56326000000221954e1c000000dfad436c00000069f84f6a8000000f86732e2000000f47bcc5140000008921243e000000216943ae0000000a5eaefee000000369938c04000000e3e6d29a0000001feb32fc4000000c462c13d0000001f8c2ec5000000275e0b9bd00000035db1e12c000000d0a273e10000002fdb1baac000000feea6a9f00000036cb8f3ec0006be9ae83ab100000099bb8caf4000002caa41e380000002518072400000009d6406d0⟩,
  ⟨10000128247,104481,23,0x16f6595ff00000051e863c3400000162278699000000920960fb40000050c2d7bfc000001061add4d00009dcd7a374b40000002318501e00000063fe534480000003bca4b7f0000000c1a92c20000000213842698000000bb67038e0000003938bddc40000014920e45000000041fa37b700003cbb524c1a60000004cda3059c000000e8b0b513000000ab282570c000000b9664b2e000000311c9057c000000b4ee216a⟩,
  ⟨10000158277,104480,31,0x252e955880000002ca854c8800000096334cd4000000263ad0ff40002f98ef13623000000596a492680000017d2523700000056e1845684000000e9650ec90000004bb9c394800000129a30d98000000681b3988c000000e8a6d795000001dd382e32800000b15209d820000004529a5a000000048d6886e8000000a2281a1d4000000b2605f38000003899993f58000000a4e04c6d000000275c92d3c000000a22a4b36000000456a1063c000388046240eb00000040780c834000000a2a41ee40000004cd98716400000113ea1495000000576804a98000000c82e0f87⟩,
  ⟨10000248367,104480,26,0x3178e4d00000000aca585870000007fd8dbb70000000f9e55de8000000411853c140000014ea547960002084548d0318000000b96f3ea90000005188c714c000000a5f11c1900000034e945244000004156111dc000000216843ed4000001736af6b00000001faca9ce000060be8a09e330000003cfaa4478000003e1a888b200000032691fe040000502d207cae0000003ed99af38000000ee604f5800000036f80fa20000001622632cb0000002ca909e3400005861240252⟩,
  ⟨10000278397,104480,24,0x263c65c0800000168e575810000003b0a59aa800214a0369646e0000004cd9d23c400001897611d190000003e78445680000010a6906fb000000411b3ed9c00000204acf9280000002979bd04c0000027268d9e5000000429b354cc0000010e20d3a10000002588ad438000c351564a8950000006809248fc000000eae857c30000002f9a10dd40000009c2239e500000051e88846c000000e3e61fbc000000260885fb4000000d8a0113e⟩,
  ⟨10000437787,104480,30,0x33c861614000000a5237fa0000000959bdf89c000001786576310000007a1a5c9680000019d7132b60000004f7a4896000000a5cb312fb00000047c942780000000c3e900f80000002319bf3680000019c72fa7100000e63d9b88bc0000013460e22a0000c10ec936ab000000114a8b54e00000045fbab0e40000009fa8a60c000000308aa7450000000edac8ff90000002758a3d64000000f6a88b1600000020789c568000000a2e66ce6000001293b97150000000946034950000001fa80cc7c000000a5e62b880000002849881600000011b622032⟩,
  ⟨10000497847,104480,27,0x90217a34000000251c5809c0000016baf5dd3000000477856ffc000000ba2358c50000003e7950274000000c7a916f3000000873bbba9800000113e2e75f00000090ebb98d8000000d9a4e13900016f6b0ab547c0000016526a546000000690c28b70000001b0aaa1770000002408a791c00000130a489dc0000baa468213600004f57d307e4a000000393a1f304000000de2278ee000000288a1c1f0000001b1686829000000ccb99484c000000fa724a360000002cc88c300000000c2f0103f⟩,
  ⟨10000017367,104481,28,0x3f5ade62c000000e9e170150000002fdad9664000000a5ef4b9c0000002abaca0ac000000c8e924c1000000d498c8240000000b56b12de000002562c4455c0006efc1e7067100000054fa40b500000008aaefd9d000000362abad84000000d5a8e4dd0000003068386500000030930c3ab00000054ca2ee54000001ffaa827c00000297592089c000000c92876ee00000068fa96604000000db26407d0000005f4b8b22000000129e82b6a000000263808b3800000095261c630000005ee9023e80000007fac00eb⟩,
  ⟨10000047397,104481,27,0xc7a98cbf00000052b95e9a8000000b5636c2f000000275ad7abc000000c1a34c8c00000042e850bac000000b965418c00000024584d464000001516f063700000039b9bf120000001492ef3310000004028bcc1800001b5d22c13d000000402827a50000000c0ee90840000003e681d730000003b4e66fd0000000792894b040006c5dce04bca000000413c91f0c000000f9ae443d0000003ce99016400000093a635c90000003e688bc84000000abaa246f00000025eb8319400000093b0059e⟩,
  ⟨10000167517,104480,40,0x3328650340000016ae3863900000056c961544000096f4a37b050000008c69d9a3c00000210af519100000026a9d417000000087e149940000001fab514ec000000a121278f000000b998c2f480014aadfe10746000000540abf4cc00000125e0fae800000191a83c50c0000015160e54300000049293879000000143e6d23100000028bab317800000113e4ca670000007478ad57c000001ea6cacc3000000311c29f780000009aa493e40000001fa9a4180000000caa8796d00000027591d9bc0004b77b6c5eac0000002fd997390000000c460594a0000003249941b800000213b045f8000000332990fb800000214a843c300000034188ff0c00000092682de800000074388996400000104241a210024619f298080800000115ac0176⟩,
  ⟨10000197547,104480,32,0x4959e380400000107e38941000003fa1b5ef70000015aa6f4a3900000048394ff6c00000083693eef0000002709ce86c000000f16334dd0000002639ccd60000006e7e731cd0000008788cab1c00000114a310250000002588c3ecc00000084b10c6b00000032a83e478000049bca2e5f90000004feb37974000000f3e0d7a00000003299b3ed80000007fb2bc50000000222aa65ac0000008870969a0000002b2aa13c4000001637081c80000002c0b1fe90000000be645999000000285a14034000000b6644f2000000035d8937e800025755f04a0a000000be5a86bd0000000a5e40493⟩,
  ⟨10000287637,104480,32,0x3898e2640000000d0a56d42000000413ada398000000982159e9000000284bd64240000009461579b000000ed2853054000000c9a543500000008d084bd100000011ba72d3d00000036c84b30c000001772326790000002c9b48c90000000e6e71d6200000055e84448c000000ba2307af0000007439beb080000015da6f2e800000035cc3a344000000edaee7ed0000e6729826de00000015cb0810b00018e3fdb9edf4000000a2e8770000000025ea1cc1400033923245ec400000020da1009c000000df643bb3000000275987f0800000084e61f1b0000003f6c0799c000001f6600c72⟩,
  ⟨10000317667,104480,36,0x6c2be3d4c000000cb6180b1000000530c5c9c8000000df616c8e0000002d6857ef0000019fe2f51450000002ab95292c000001ed63427e00000045284fc140000012d653ec00001d2ceb8cdbac0000008ff33418000000882ac9858000000a2a725d800000021f946cc8000000a2231894000000263a4565c000002f4af030e00000055593e928000000f870ea6a000000605838cd80000015ca4de3d0000008e1ba9fe00000007fa49de9000000207ba30b40000010a60890a00000020db9d06c000000aee06ed600000044fa1bb0c00000167f26c68000000851b1b02c000006f53044130000002ab905254000000892a148900000047ca02254000000b0220421⟩
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem checked1_264 : CheckedRows 100000000000 510510 10000000000 63338216280 xs1 rows1_264 :=
  checkedRows_sound (w := 104481) xpos1 rule1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def rows1_288 : List Row := [
  ⟨10000381003,104480,22,0x3668e2348000001352188cb000000e40be06540000012aa77e6e00000026a95df24000000ccaf7573000000bff8d9b04000000bceb527f000000222c52cfc00038ae3e73e2100000021fb4cb7c000748c4e4fd0600000053f83f3300000012d66e83800000038f9b5db82d0536cbaccc610000003cf8a93b4000001636293fb000000524c1e04800077319e07261000000879c18f3c00000110644773⟩,
  ⟨10000411033,104480,21,0xf3af82950000006f9bdf080000000f3e574ec0000002ea957028000001492d58c7000000207ad61d800000113f325b30000002fd9b2fbc000000aba6c8380000004f59ae2d8000000b9e2acec000000798a2aa24000002692aaa7900000067292574c0000007fac88b1000000281b1e6c80000041dac1ced0000003939851900000018be20f3b0000004d1882f20000000ec280a39⟩,
  ⟨10000501123,104480,34,0x20c8648bc00000088ab90940002cad6ba5fcc0000000b32f733a0000010eec53000000000962b357e0000003089c7f940000008ba71970000001ebccc60c4000000e6f0f834000000216abbe040000056968ec73000000aa19b9b90000000b5a8d6bd00110e211b354e8000001fb30d41100000049acb4378000003d76cbd200000002d682efa0000001a424b04b0000001fd82b9a8000000dbe2ac05000000389ca96400005cdd76092fa0002650d0a23bec000000ef2a7a27000001b0381bc44000000c8ec657e0001df4ba898aa400000138ec494f00000234e989270000001532022e700000054b880bd80000019caa01eb⟩,
  ⟨10000020643,104481,28,0x3e9cd55340000047c714dd2000001adec4d704001bc5fb67268600019ed44b48fc400000821291e380000008afa4708c0003472ba10fcb0000002979c2c00000001d873077600000020483ed5c000002692ceb9c00000050fcb61880000016368d3a30000009f5b34a140000262524c3ae0000003e192f0e4000000fee4b3000000002dfba95e8000000cb62a56b0000003568a07b4000000d4667b0500000020791ad8c000000cfea4c7b000000483a11c84000002b8aa288d000000294885b0400000147ac0c8c⟩,
  ⟨10000140763,104480,30,0xd34ce426400000097ab8b11000000be4861ef40000010bab72ca0000002589daf2800007f4d23421a00000022a8c75d400000507ab172100014b7829c1e18000000b320f2b2000000207cbc148000001d0e4e47f00000127bb354d00000008332ae5f0000003179ab34800000118669cc8000000474ba5e1800000a922e891d00000028a81fb38000000d9a073030000001f8b9a2c80000013b2a64620000001fea15de000000167e64c6b0000003a7b0cf140000053da42b9a0000005f4909f5400000092601cc6000000224884fdc0000008ff2049a⟩,
  ⟨10000200823,104480,27,0x9fa3924f0000003b98ddd9c000000aee363d700000027e8d81b4000000c9215528000000213cd5020000000b32f45ca0000003419c7bec000000f7651ddf0000008d0c3b41c0000016ca0d9d9000000fcea3551000000099e2cd840000004c792d6700000051bee9b3b00026cb689a4bf400000084b289f000000049189e0dc00000303aa6fbf000000906997e1400000093b042ed00000027f90f77c000001a1ee2c4f000000407b88d1400000531f011cb0000005728021c00000014f6e0299⟩,
  ⟨10000230853,104480,30,0x27e8e2be4000000ba257f620000002c9b5996400000173255da90000002ea955b9400000157a955300000015a5c53a3c000002cd2532b5000000a0db4977c00000125e523c600000030b945f700000014ae4fbd300000026a93e534000000b9e0efeb0000004f5837f38000000cf20dd2f0000004ecc31550000000d424bd130000002e49a69a4000000ee7097b50000002459a3d70000000b96068340000003aa8983e400000081e04867000000234c12154000001042a4737000000851c90f80000000a2e23885000000222803d8800060a67e8069c⟩,
  ⟨10000260883,104480,35,0x8c679780000002022ae26a800000099e970d00000005609588a000000135a35e6400000021f8517780000015e233d0b00000028ac4ddec00079e0ee7234f0002f73449c595000000131230e0e0000007e98bd4d0000000f160e99d000000477c37e380000008368dc6800000027fbb0e700000026860c26f000000326aaf56800000080e0b5120000008c6baaf44000000aae2aac90000004919206a800000197287e0700000045e81d240000016e52e6e25000000326a184b000000207e64f44000000743b0fd44000422f7f0396100000182aa8d2b0000001e2f030850000002c9989d58000000bb601b210000002858064d00000021e2e1250⟩,
  ⟨10000420273,104480,28,0x9d7c65e200000013de1812b0000002d39de6c800000098e972a7000000260b513bc0000019f673a2f0001b08768c9e00000000e97117f3000000231a41bfc00000ff1a304f40000004388bf118000000b5b2e26a0000fe54cab35380000009624b25a0000002fd8abed800000089e4a52400000031782632c000001fb22982700000022ea25470000000a2e48e070000003e9820e3400000084a66aff00000053fa11f840000016ba21ca500000058da0410800000098220c720000002d9b830c0000000c8200435⟩,
  ⟨10000450303,104480,35,0xd4698f62000000588be32b8000000f9e97bb7000000474bdb6440000020425625d000000249ad6dbc0000012d6348ce00000054594e578000000f6a930b900000022784b6ac0000013365294100000049a8c7e74000000b3e30dea0000002279406980000007e2cfad40000005188bd3440000010ba4eadd00000036c9394cc0000016ae4ded70000004a18b7a40000000d762cd2d000000dfb8328880000016228c4a4000000689c2f1a400000093b2b613000000224cab8400000008ff0a9f80000002e58a98480000019ee28ea60000008d2b9fe680009ac56aa56a100000032a912d300000054ca237b80000002cca08af800000126a01766⟩,
  ⟨10000029883,104481,36,0x23fce44dc000000e1278d230000004afa5dd0c000000aae76b7f0000002079571c4000001e1a14123000001f6b9d0418000000e6e540310000003a89477780000014df316e7000000da08c4b6000000081e112110000003e1ac43580000011b6d0f1a00000056794132c000000886f00e6000000366a3e5dc000000e26ef7c0000000545abbf280000010468ddd90000004fa835fb80000007facb9df0000004f782e2fc000000df62b7c20000007d6ca5914000000832a87bb00000036f99f550000000d5a072450000006bcc1c8b40000022b2c6d0400000032081ab640002e347e03d960000002cfb0f334000000fd6426880000003f6a069a4000000d5a80048⟩,
  ⟨10000059913,104481,31,0xd5ad8d030000003fbb60e680000017bab77ef00000037eadd2b0000000fd6372aa000000491b5ad000004b3e7ad65cd0000006d59512e4000008d6213265000000bbb94a828000001cba11bef00000065a9467a0000000a067141e00000053fbbed24000000aa24f880000000639a3afa80000008124c915000000b1ebb1b1c00033e7d72ae980000002279ab684000000a06aab06000000659c281e40000008d2a8c2800000027591d048000000e9e4704e00000070b81aae000000095204615000000474a0c23c0000013de42e49000000213b0a04800000863e20bdb⟩,
  ⟨10000180033,104480,42,0x6638e23f400044fd7a37c060000005b785d4cc00000090217239000001235b5ad94000000d7656ac3000000c1d95a9f0000001dda1649b00000026a8d58d00000011de3524f00000052bb539d000000087e936370000002518c5b2400000107e508d90000005a38c1f8800000297a4efc0000000786bbbce800000087e8dd0c000000350836f3000000123aad87b0000002168355c4000000f762c5c700000034ebb1048000000e124c26100000025492c5ac0000036824ac350000004b5929e200000007f689a82000000320926158000000a5228c15000000497822040000001257270c40000b6250819b5400000130a265bc00000034ea982f40000009d6c3df40000003b990df540000019724304e0000002cca064c80000008ba41606000000227b03db4000000eaa20708⟩,
  ⟨10000240093,104480,26,0x25009d863b3800000113eb79c40000003f68dd8d00000018831568c0000003dab52d3400000155290e670000003bc94395c00000123b3069e0000071f0abcecc000000dfaaed0400000055ab324f400000138ecc39800000047a8afec40000013de6bacd0000003f68a80d4000000cf2492ae0000004708a28480000013de67f3300012fc7db1edd8000000a1227a5b0000003aa818808000000b7e84b5e00000032681189000000091703ddc00000050fa09e1800000090200b3c⟩,
  ⟨10000270123,104480,42,0x35cb6487c0000007e318ade000000d53a600ec0000015e297fb400000034eb5e77c000001463178e90000004d4bdac0400000099a7654700000045e856c00000000fc2b497b00000029394feac00000115b3313b0000002978480800000011d291c6a0000003cfcc56e00000014de70c15000000267841b7c000000952b06190000002128bf5ec0000064522f9ae000000216cbd874000005dd68f4be00000028883c1180000009fe6de97000002f9dbb241000000093a8b10400000032d9ac18c000003c5f2a8fc000000284829ee800000093a89e9000000037881fac80000049bae74e600000033c89ce68000000dee065c8000000849a983e4000001a42e5a3d000000465b931f40000010d283cc80000005a380b5ac000000e8a8214200000064e8839e0000000aae20137⟩,
  ⟨10000300153,104480,36,0x20c8e5e50000001b46d96b60000003519632fc000001352b850c0000003ddadf20c000000da6b6d38000000293c59fb4000000b5b367a1000000414a576500000049ee152cc0000002c9b545c000000162ab512c0000c2e5fb5239000000084eb2ca800000030ba477600000017970de970000f780f9365d4000000d9a4cf6f000000545930e240000012aa6c24500000028b83083400000124b2983100000025eb24420000000d9ac8dfa000000adaca3188000001197285eb0000001fa8215280000015cec73720000005e5a969400000010ba24c4000000116dc90434000000b02439d80000002d588bee000000125702f4900000056780ab9000000081e61d34⟩,
  ⟨10000422583,104480,35,0x100b1845c00000046595e5340000008ba96d7500000029495afbc000001e165559d00000053a85547c00000156a746200000002499d0be4000000caa7144900000020da44b44000001622b119400000027fa42a18000002632cfdcb000000419abf6cc00000143e4f4df0000004828bcaf800000260e0dcfe000000366cb6d20000000d762d45d00000058a932dc80000014422c4590000009efcac6d00000013126ae0300000023f8222e40000010d2e835600000027099f9a40000009d627972000000407c1d374000000b572709d00000036cc9b9d4000001cb20692c00000045e90ac10000491b4e02995000000323887aec00000243b003e1⟩,
  ⟨10000452613,104480,24,0x3e4c6106400000098e55f9f000000929ad436c0000009fe34a5b00000046eccde34000000baa33604000000495b437fc00000179eb0d4000000048ebb54900000009faad06b0000005c483403c0000008d22bdd2000000bcf82cac80000010832ad5d0000013409aa214000000baaaa3b70000007e8aa4bb400000336ac9284000000576b217100000012aa05a760000002d9912918000000caa8437200000033f805ba0000001256c1676⟩,
  ⟨10000062223,104481,26,0x6bcb6600400000115a1941a00000046d85ce8800000107e16a810000003069d9f7c00000157ab61330000002bb9cd048000000f1a931420000004af849c0c000001df25209e0000007989c166c00000085ad054e00000025e939bd8000000a2a4deac000001ad083586c0000051b6cd0b40000005558b1acc0000013b2aaad5000000549925a9c000002abe4914f0000002d5824060000000c46472ba0000002cac130e00000008d284b8b00000031188880800000192b2041a⟩,
  ⟨10000122283,104481,33,0x1f4e3982000000020d8e5eb40000146e6187bb0000013bf9e065c000000dfa3804200000029485d7080000008861692c00000515dcd95d800000c44255b4c0002684739d4a0400051767734b900000003698518bc000000a161409e00000030b9c9eb000000126a71967000000221844fc0000002c7a6f3590000002219390d8000000a526e30f000000326932b84000000b9eeba3500011395ab2ac9c0000011ba48d8500000044181da10000002ad68676a0000002c7b1908000000355b255330000005c9c91080000001426c42d30000004aab8fca000032bcf6438670000003a2b8bd6c000000cf30161c⟩,
  ⟨10000152313,104480,36,0x37da655ec0000007e2386ea000001062cdc438000000c7af67a0000000303ad9c380004c184234cac000001026cd12800000012ee33ede00000039bb4efac0000011f293ade00000048e949b0400000080f31e720000004fb8c63ec000b46f2e117f500000032a8457500000009d6b13d70000026accc12c400000625b0fc5600000031583ef180000009820f2630000003088bba8c000000bb68eab700000037bab7bfc0008b9c120cd8a0000001faab2cf400000129eabe660002dbc2aa288780000007e206a7600000020cb14340000006c2323e5e000000434a0edf40000007fa4356600000027fb8b700000000eaa42744000001670b88188000001e4a41423⟩,
  ⟨10000182343,104480,29,0xeda78a0500000052bce1c3800000fd22786180000002e58df06400000093a37b2c0000011a2bd9990000002056d647f00000033f8d32200000015da941db0000008eb8cfe70000000aca73bae0000019d0abef0400000310a2f4d8000000356a36584000000abb2aedb00000144f828158000001b6f098d1000000266ca5e58000000dbee927a000000212a1e3580000008c6a73400000001fe91b5e00000009fe0488b000000303c91bb032766e672c35e000000037e80d010000000bf6028cf000000549b04bfc0000012bf21224⟩,
  ⟨10000302463,104480,31,0x114a992280000004a7963aac00000289a38b570001c65749e249000000093a187af00000026785f814000000ef2b742200000020c8cdfc400000117e92921000000648b49d2c00000238a725200000006c59472f800000080e915390000003039bbcbc000001e1aeeb58000209af8cbacdc000001516acf28000000b84babdb8000000caacae7c0000002c7a2b828000000e12cac040000005379a69c8000000e4ec89e50000004b5821da000000104e6852600000121499d8f8000000f3a664900000003208929880000011b6e1a9200000022ea8370c000000a2ec04ef⟩,
  ⟨10000332493,104480,33,0xfda395f100000023f9dff9400000151637a7f00000077ca5d6ec000000bb6549e00000001fdccfdd000000604713c8500000022e84ed5800000345f33a2f00000063bccc43800000162252a7b00000088aa3f270000000c9a8f35800000050fa31bc40000014ea4bc5800000058192c58c0005dbe7e4ad9200000028b82a33c000001e1689faf00000035c8a41e8000535ac628ed60000008fd9a2690000000e96a88e700000022a81eb3c0000024e2a53620000002cca92a100000013eac451d000000350a906a4000000fef23ed400000049188e480000001442232f80000008e1884d8c000000bf620317⟩
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem checked1_288 : CheckedRows 100000000000 510510 10000000000 63338216280 xs1 rows1_288 :=
  checkedRows_sound (w := 104481) xpos1 rule1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def rows1_312 : List Row := [
  ⟨10000454923,104480,29,0x18be18d920000007689614b8000000b3f1839f00000022495f83c000001636979290000003bcb521b8000001fa6b3c5a0000008fd94def8000000aee3291c0000003f5a43d3000000453ad0bae000000428bc0ee0000000b5730271000000281abc7a4000000e120eeb60000002edab86ec000001f4eabf97000001d8dc2a3e8000001e4b289bb000000603899ff80000016ba44e6c0000002e8c12134000000ec20425f000000465a8f48c00000107e434fc0000004f1c8c260000000a2222aea0000002038891e400000231aa103f⟩,
  ⟨10000004473,104481,24,0x3178e497800000129e38b1f000000ec3cdab58001f96be636378000000311ad74f40000008867466a000001089950a2400037d9ba53e5300000048ea4f1f80000017ba53be600000022a8bd4640000033fb0e350000000792cb206000000097a2bd8a000000294a2cc48000000f6a0a65900000022192951400000099e87cd100000038981d0dc000001b6f05b9100000053da0d814000000d470307c0000004faa8b10c0000016a242974⟩,
  ⟨10000034503,104481,28,0x5eea65bdc000001292393620000002f3a608bc000000cfe7507f0000002bb95035800000138e139a6000000878b4991800025cd1ad19050000003329463e800035eb620febd0000002f9cbb7480000014724c4b30000003b692dd4000000107f2b19800012510f92ba38000000a12c96be0000005549a366c000000b9208b09000005396ca0b54000001526079f200000044d81e60000000120e274a30000002a88932ac00000310b03e4b00000024e88c998000002a3ea31f30000008d09092840000016dea1dc9⟩,
  ⟨10000064533,104481,36,0x7fdb61320000001b1b16cc500000020d9d8d88000a350e2f59280000003cf851854000000c93141ec0000003248ccea80000018c31307c0000002c98cb198000001472924e70000004f7bc6384000000aa22fc6c0000004a693b7cc0000010d20d56c000060b93bb4c400000013b2ac72c000000b67b2f6d40000016528bce1000002ce88ae8e000000157a47f5a0000002ca99d97c000000b26e6915000133dc6a9857400000265ac5d670000002caa170140000008364565700000026399387c000000fef24e0a0000008b481137400000102a6355b0002682388887d8000000f9221c560000002aea843d000000087ec0f3800000027e9829b40000012e2207df⟩,
  ⟨10000184653,104480,30,0x5ae8e558800000159eb91cb00000039b9dbbbc00000149296cb00000004659ce08c000000ca6337bb000000315a4c664000000eaa128810000003cf8c6fbc000000bce31ad8000000320941970000000e9eaf7d40000003f0a3bed0000000d762ee2900000035dc3ab7c000000dfa2e29000001e581b3844c0000009820dc670000003238b1134000001bab2ab6c00000053aaa4c04000000c7b08a610000004aca1de6c000005f662772200000021f9196e800000159e057fc00000059690d534000000b32a31640000004419054240000014ce61239⟩,
  ⟨10000214683,104480,32,0x1a22863e18000001066b66c5000000c389d3de8000000d4634b190000004659ceae400000300ed22f1000000612a477a000000162231c90000000251943b280000016f6afe1600000021f8bde800000010a60f54e00000028d9b809c00000098ead9f0000000477a361980000007f64d104000000240933f68000115c2a0b7c40000003a8b2b3900000010b26ab27000002a758a23cc0000011f22683e00000035d815fa000000156ac444c0000004c298dfe400044c9124341e0000d494fa8bba000000159ec2ec6000000c33c07f5c0000018e6210120000009d7c03660000002146606a3⟩,
  ⟨10000304773,104480,30,0x3898e2eb8000000f92778090000002f9b5bca800000089ef33b20000005949cc68c00001208612990000000420949c0400067f31ed250e000000d348449c800000159e1044900016259f8388e80000010522d6700000001fd9341400000007e22b7bb0000004208ac06c000000d72a9f08000000c3eb2306c00000093ac7a2300000034291a338000000e3e06848000000ab2c97e3c000538f6a05d6c00000027f9166cc0000010520594e0000002c9911ea4000001baa238260000002d588d7e800000117e20a810000006ff881f5c00000369e803d4⟩,
  ⟨10000334803,104480,21,0x5eea373600000008d595a854000000a4f351b600000033facc95c00000089e91ea4000000918cc3658000000cb6b0c8b000000285c40938000000a2e1007100000025183afd00000015ce4df8300000020da37a180023b4f72ec8ce000000216c2fb34000000952cb2780000001fa92936000000120ec71200000002c089b5ec000001106c69bf0000002518939d8000001882442cf⟩,
  ⟨10000397173,104480,29,0x6aee197d3000000245ae4dc000000098ed85e2000000768c5e88c00000147b3760c0002604e795d25c000000b029698a000000369c5a014000000d42145420000006b4aca5cc00000087e725fa0000002d583f0280000011deafa390000004f793cad4000003f2e6e8a8000000315a395640000013d62e1c30000008b18321e800000099e4a8b800000051092a29400000130a8a4ee00000146a825064000001186c684200000054b9992c4000000d7224cf20000002408127c400000084ac389e0000009ea80cf90000001c6a81a96⟩,
  ⟨10000427203,104480,33,0xaba38bb000000056c8dfcd8000000e9ef5c4200000037ecd49400006208d2343770000004a49d077400000269e9408700000161aaca4d000000099a318650000002ea944ad000098da363117e000000285cc05ec00000084a8faf700000098683ebd80000050426f35300000041483b31c00000080e0e1760000003419b50e8000000c9aec1fd0000004929adc60000001136cb1900000003238ab33c000000b4eaabfc0000001fab21ed000000104ea86170000004c28a05e4000000e966609c0000002ca812de80000013fa047ba0000005b2c1136c000000ee6844d600000087388c42c00095815661941⟩,
  ⟨10000457233,104480,26,0x495b60420000000b7e15723000000470ad1334000000ccab345300000043883bfb8000000a2a4e3cc0000002f38b51040000008baac9db000002a68caf94000000126aeba5000000028a8ae58c000001882c9b6f000000222826da000001697e288b400000032681e87400000184a66b57000000234a9a70001a5a52e68664b000000260a14720000000c1a04e9e0000002bba8ecd800000125723863000186380b8a6300000023f6a0a770000008b48027bc000000baa20920⟩,
  ⟨10000066843,104481,25,0xd0a58c810000005309df3940000016ca143f500000020c8d0aa4000002c2b331ed000000207acb0ac00000165a5289700000070bcc92fc0000011d231c53000000ff0cc4d4000000084e304cf000000326c40d44000000a2e6d0bb000000620831f1400000130aac7070000002c09a7eb8000000d5aa955700000036cc9d8540000020f243ddc0000001feb0df180019dc7528264f0000005428096a80000015e6a0f65000000266a82b9c00000147200833⟩,
  ⟨10000096873,104481,26,0x53fce02e8000000b96b7564000000801bdb2140000009aa1560d00000020d851c04000000836b1f00000000407944cf0000003646312160000004978c4548000000d42301210000002d58bcb440000012566d6dd000000216c34f68000000a168cda0000000323b31cf000000085a2c57e00000040792a9e400000332ec8f1200000095981a32c000000cfe26733000308a23a921e8000000c2ee254b00000113fa891e800000133661eea0000002eab0765c0000012572166a⟩,
  ⟨10000186963,104480,38,0x3179df990000000d72f7e140000b0651a5c2200000013b316fe70000002a8959db00000008c61635300000022785563c000000bb6748100000002caacf15c00000126a337120000005918ca0c00000015e6f175e000000234a40ed80000012d68ef560000003788b9980000000c8f0d02a000000b4f8a7b18000000b2aa8f4c00000032a81fc98000000b32c79d500000026699b4b8000000812468d70000002c0999ff8002628c7a666b90000001fe8961c000051fb362555f0000002f9b94018000000c220415200000026698f4b0000000c92c380e0000003c688c658000000baa82693000000323a898700000020f2a1a160000008f7c85d9000000129e0146400000044dc0232c00000ba7ae01b6⟩,
  ⟨10000216993,104480,30,0x878ae537800000083258e900000002eac613440000013de571820000002548da43400000126a9624a0011eac168d50380000009d633f9700000020c84dbec000001606f26400000013b5ac55f0000002ceaaf316000000275abc218000000b960e7d50000004c2ab63c8000000b1e6c60600001fdbd82ea9000000153e2ad23000000311aa5fc80000014626915f000179d3f8a3e5800000119728cf600000056081dd500000016ae241f4000000554b0fec0000000c8e223d10000002df8850e8002f36e72e116900000021f903b9c00000089ec06a7⟩,
  ⟨10000337113,104480,30,0x3b9a630a800000396eb8a4d000000326a5ff7c00000144236b97000000351855a54000001a5b34b650000005679d19d80000014eaf3c730001b1a4284e17800045c00a91a2b00000028494200400032069eb056a0000003aaabfcb4000001196adecb0000044abbb6254000000d8a8cecd0000009ef8ad210000001346ca14e000002c6ab282680000010e309cc4000000588a241a8000001552486910000001fe81ff6c002938e1645f2400000037b80e8c8000000b5623a1b00000041fc8dabc000000b3f2343b00000037d902c800000008fe40ad1⟩,
  ⟨10000461853,104480,26,0x2218601a000059ab1337ea50000003269da300000000d4235e0d0000004a7b5436800000727a34744000000849a4d9dc0000014269273d00000041f843a400000010a6309f50000020df83d51000000129a8e338000000222bb4788000000c3e6b1740001f5e5892c138000000a12295830000005948245040005e73aec75e5000000266b16200000001eb64528100000074aa1365c000000dbe642a80000007d098f1a0000000c2243c43000000203b0b2200000008362157b⟩,
  ⟨10000491883,104480,21,0x117a955d0000000545a53568000000b26341070000009b4ccd82c000024d12323b9000000297cc7e24000000c8310ba10000001f88422d0000000d0a2fec400000069093de900000015b32d5560000007d08b0e18000000d3a4b88f00000020c9ac0a8000000d472ade500000093882ad1800000097b07ab800000115199a95400000374ee2ab60000002ca8858540000017f6604a4⟩,
  ⟨10000101493,104481,30,0x3f085d6b8000005c7ef6e3500000022acd8b1400001066af5d2b000000402bd73a800000329335c2a0000002168cd274000000a2a516f70000002cc9c1688000000d722f38600000072e8bc5c800000081e8ee7200000037b8bb4680000086668e12b000000428ab5ad00000012eead4070000003428b3530000000aaeacb880000001f88b24a00000080868c72e00000020c931698000000f16cc1e2000000461aabb88000003c030722000000028489b9ac000000cca65b6c000000419893fa0000000a1601683000000d97804168000000b4e40046⟩,
  ⟨10000161553,104480,31,0xfb6f97120000007a68e56b0000000952180a700000021f85cdc40000007ea57253000000441bd79c8000bbba7e1595a0000004c2947918000000f3a319ee0000003a59bae0800028002a4dd4b00000029793233c0000024be2c380000000839bb09d8000000c0f0bbfc00000035daac17c000296132caa28000000ba0b29768000000a2b07ef100000040299a790000000886863830000002e8a14de4000000b922480200000072580d3e400000c4a2a2f670000009a4809b84000000a2a625360000004d1b071c4000001862c14c10000003e99023400000012e200116⟩,
  ⟨10000191583,104480,19,0x1606567f40000002ab8d84f0000003c93330530000003268c62c00000018e6f0876000000413942068000000d0b1071e0000003f693f9d0000000abaefc8f0000fabe183e4680000007e22c35c000003771a28e700000014c308b0800000023f89d2500000009aa460e8000001a0d813ac8000000ef264cde0000002f380d89c0008cad4321769⟩,
  ⟨10000221613,104480,26,0x2df9e0a7c000000a2e7715300000035c95a4840000009fe3350a00000036f845c840000009fe91701000202a93841e540000008124f63c0000002038b7ce8000000eaecdbc70000003a5b349a00000008aa0b739000000477b2d2cc00000083649b800000002e49a324000058b99a07ef900000053fa9ecf0000000e6e06e0b000000648c16d480004699ee258e9000000c758956d00000008fe04bcb00000041f90aec80000049ee21852000000341a82afc000000fa620178⟩,
  ⟨10000341733,104480,23,0x15da978950000007929dbab80000011de162d40000004af8d8b240000007fab42db0000002df84aa30000001a7ed1450000002481cbfd1c000000f3aee4a20000003789b8cfc00000176e0df9e0000004febb4fe40000010526cc4100000033ca2fdf40000009164ad2d0000009e1926998000001c5e8911a0000015a5b9c46c0000012be452d400000225f89375c0000009fa44b060000002edc917a4000000d062449b⟩,
  ⟨10000371763,104480,27,0x10a2596310000003e9856aa8000000cb695812000000258cd4fa0000000f76334080000005e194b0b8000000bf7124180000003e7b485a800076dc5610a9e000000251842828000003d428fe0b0000001f8b3afe40000009fe0e09e000000492833b340000007f66ccf60000002df92cf940000011d28ac5f0000003fb9a5014000001292a7df900000036c99e730000000d3a869880000003cf890c3c000002006e42740000002d698fc280000011d242b9c0000bb616a85b6400000089ee07f7⟩
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem checked1_312 : CheckedRows 100000000000 510510 10000000000 63338216280 xs1 rows1_312 :=
  checkedRows_sound (w := 104481) xpos1 rule1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def rows1_336 : List Row := [
  ⟨10000381213,104480,28,0x4d18e5958000003b3e36eeb0000006bcb5521c000000962f4f3b0000002e4851120000000df6140ef0000002eda5007800000088ab2b64000000441ac5968000000aba103170000004a68b07a80000024e30ae23000000470c2b62400079f6422a9a80000002ab8a71dc0000013b2499d90000003628245dc0000015ca88be50000002eaca252c00000157b278ab0000003cec9359000000085a024020000206a5807474000000eaae0f0300000038988324c000001526e0a280000005408821500000014ae800bd⟩,
  ⟨10000501333,104480,25,0x88a18159000000213c604b8000000836d43c80000002abbcdbb4000000b66730f30000016c4c4bec400000297a71b2c00000139bcc6698000000e8a2f6b50000004d68bb9800000011de8bc42000000294c2c6b00000007e22925c000002b7fba35c800000081e087c60000ff5e589f4d00000024fa27d1900000030f99e8a8000000d3b279310000faad5c1d934000004382669b50001a4920915b54000003b66c4305000000885c90a3c00000273a024e3⟩,
  ⟨10000050883,104481,29,0xd64e555670000005678d11280000014c2944120000003299cff6c0000180cad3aa900000037d9cd8ac00000115a124ce00000056cbc90a4000000f9e503e8000000a6583ecec00000101e0f2540000003ce83c5a0000000dee0d7ef000000311a2fda4000709016abc360000001f8a2c7a0000000ec248b88000000c33a1f9fc000000a5e27db000000085db1ec0c00000104e66ac300000045e8963cc0000013c664ad1000000342c0ef68000000c0e03018000000393b8bc5c000000c5602b210000c7faaa892b4000001fd2c1fcb⟩,
  ⟨10000080913,104481,24,0xd9b962b80000766473385ea000000306bdf82c000000f7676737000000284bcc9d8000000ec2531c600000022a8cb97400000150a9273800000031e9c2538000000a160ea6a0000007a6b39a4c000000a362b8180000004f7a2ce50000000aae0a1540000007feaa7d24000001d0f090d500000047a81b01c000007d0e66b340000002bba98c28000001246e51b6000000320911c640000016ca02586000002372b088b0000000962619b9⟩,
  ⟨10000110943,104481,24,0xe8d8e49dc00000675a385e000066cd3dbdb45000067960ab31df00000054cac9a0400000110671dc100000027fa46e0c000000b671120d0000004ac84390c000000c220f5530000004b5a3943000000123a2dfb2000000234a36bd4000000caaca75c00000042e9a7bc4000000f8608f8e000000681a214e000000273e8710b0000002edc1aa5400000150b04e3c000000540992c94000000926a446d000000212c097bc0000008c661125⟩,
  ⟨10000231063,104480,34,0x249b6096c0000012d6363610000003e69d8250000000a071546d000000aa0a51adc00082fd9214293000000e1e84b2cc000000dbf3283f000000297ac8f10000000d0af1dba000000594b47240000000be65001400000034e9bfa08000000b570f30d00000046da3b95800000318f2d3d60000003428b4f380000010a6cd01d0000003cfcb072c000001cfa4c05900000036f92ded800000081e6acde0000003249a7bec000000d06c924b000181341899b7c000003676a4fcd000000576a9081c000000bb6e2f3e000000b6cc89c840000008d3020280000002ca807aac0000012ee41b8d000000350806414000001e9e80b3f⟩,
  ⟨10000261093,104480,36,0x224a625a4000001b0f1676c000000303a5681400000373a3583500000023f855534000000e6ef49680000003298ce6c4000000ee6d346f000000306ccb62800000123a31de10000005e7ac775c000000b5a0f9ce000000266b3d7980000013de8f1840000001fa9ba0e0000000e260e2390000010778b68b800000080e2cdd10000002ea9b1a78000000fb62b52c0000002e78abe9400000378a8ac310000002d682a96000000293e8a68700000037e924c980000009fae869500000025eaa08e4000001472e65ed000000254b14a0000000257f0516600000032a813d0000000125e4458600000027ec04ba400000108221217000000578982a0800000a3be801e7⟩,
  ⟨10000351183,104480,33,0xb1e1933500000046e9e20f4000000fa6378b70001863f88ddf280000008c6d6ab30000004d48da9bc000001b7a1692d00000076d95828c000000ee715b960000005c9956638000006046b4b8400000037e952b980000008c6343e80000002e4b4c8d4000001da29274a000000216c3a37c00054453a8e7aa0000002978330800007399ea2acec0000002e4823784000000f7628a220000002bba1fbb8000000d4307e0c00000167799a644000003c16c5ef900016de91a15d5400000097a051ab00000034280f7900000013b26273e00000025eb8720c0000007eb0133c00000023f902fb800000099a0010f⟩,
  ⟨10000383523,104480,22,0x21fc62164000000a223742900000059f8d08fc00000113711b3f000000204a464dc00000178690c9f00000071ab3d19c000000d068f03a000000c42c34a6400000167ecd1ed0000005ab8324a80000015e20b89500000073e8ac2f00000015da88f5a00000042f99b5880000014ae86a320000012cba19704000000c7a64cdb000000222c13280000000a2a22fa100000273c9059e80000021e680ffd⟩,
  ⟨10000443583,104480,27,0xf3a38cc40000003629d2930000000da63452d00000039bad0e8000000107e93bc100000024084b4bc000000a3711941000000389a411b4000000ec20fdb4000000306cbecc0000000d5aae28e0000004389b33d80000015826b98d0000002fdb2d48800000087e8b20e00000026a9aa20400000270eea2d300000042f9a82600004b6207092eb00000053dba00dc00010417a86eda0000015de91aab8000000aba0537c000000324a0c0e8000000aee229700000004f59081d8000000ef22201b⟩,
  ⟨10000473613,104480,32,0xe259bc65cc8000747b36968680000002d3857f780000012be153940000001fda536b400000147a74c9e000000240c4e7e8000002fea333540000004149c54d8000001473113ad0000018908b4f88000000baa0c8fb000000324931cc400000530eab6d50000002fda2adc0000003d76ca2160000008b4927a6c000000926891af0000002a8ba3c8c000001c76865620000002ca9172500000007f685ade00000036f896128000000832e45b7000000329c8ffa40000011ea23719000000249b8cf2c0000012b2a23e90000004d6b08124000000916a15830000002a888478c0000007f60009a⟩,
  ⟨10000503643,104480,25,0x7c111a186e0000000470857ab40000008aa5565e000000231953b3c0000034d234e660000002138d31d800000099a543bb00000026a948e3c0000010a271a990000002cccbf49c000002cdaaed16000002576cb9954000000c0f2dd7a0000003b0bae4f8000002e46eb67000000092f8a632400000d073088030000003a88a1d1400146665b07fd000021baa789b25c0000013ea05a9d00000028b81172c0000017d2433fc00000029480c1d4000000a4e82523⟩,
  ⟨10000113253,104481,29,0x21a546587ba000000308860778000003fe654cd10000003bc9521940000013c6347660000003dd8d06d4000000df673a9f0000004faa46c84000000fc29146600000045eb44220000001cfaf052f00000032d8ba4ac0006cb55e8d98300000035cc34d38000012d4e4bc6b0000002708ad4b4000000fa6caf7f0000002349291c400000481727a5e00000020499be18000004412c6eef0000007cac177dc000001972c3b220000002cfb8eba8000000aba83ac000000028d90a37c00000f356017590000002a8c852c4000000eaae0cb1⟩,
  ⟨10000143283,104480,26,0x41fc6480c000002dc258cf2000000240adf9b00000007e2576140000005eecd90cc000001726f5c1b000000303956ca4000000d8ad4c640000004b8c4a668000000f3e12943000000366b42fe4000000fb63062500000054ca3bc6c0000027862c91e0000004e3a2f910000002c9e2be2900000024e82e778000000d5a0a9b500000036f8a979400000153e0a33a0000004a7ca6bbc000000a2a087fd0000014a3aa153800000107e43f350000003dd8859f800000085a40d54⟩,
  ⟨10000233373,104480,32,0x27e96583c0000011deb89ed0000004c2861988000001492b81e000000020c9e05b80000016ba7746800000020da5cbc000000087e36acc00000026ab577700000014eb3598a000000263ace894000000b3f116d30000004f59c4128000000e970f90d000000572bbc7240000007ea4e2a30000002eda362d4000001c76ed70600000065d932c34000000de248cc40000003a299c5440000020a22699b0000003e1c19710000000902064a1000000549813a340005b20928450d00000042998effc00000095243994000001110b8d05c000000ca661e1d00000070e883f980000009d640104⟩,
  ⟨10000263403,104480,19,0x13fb197b300000085d95898000000084e3550300000028d9cb0640000015ca4e8ff00000034e838784000644fda0d338000000dfbcacd38000000bb64a6dc0000002d69a007c0003c158224f800000003daa13cd400000084f04c46000000474c101c00000077c2435760000003e7b0c6f4000000e8a222d7000000465b08a8800000087e01bff⟩,
  ⟨10000388143,104480,27,0x129af60af0000018a1c4fd7000000117a134f9000001ebaa494a4000001582324650000002888c4468000003302d061a0000006d58bb0a80000009d6ed3b8000000281934c0000000088a4c4a800000090e8b10d40000014eb2bbf90000002048a107000000081e683080000002f981e500000000a22a6c090000003a2c104a0000000c226395500000024e90df1400000091602d1f0000004a1b8afe0000000e6ee1de000000035098232c0000008bb004320000004a49808380000042e600139⟩,
  ⟨10000418173,104480,30,0x5b2be2bb0000001256168cb000000293c54808000000d7215186000000b759d0700000000e9f14128000000576ad012400000158212b7c0000003e6a4a12c000000c9a3227500000171c8c5c140005e8266d104e000000da7c422f8000000a12f004a0000005b2a3614c000002ffe6c69f00000020c8319c00005c070e2b50e00000042e8a1a3800000285e8828f000000a19a1bed0000000fda46ed0000000537819a48000000952c66370000002b2814918000001b9264c2a000000d9d80bf18000000f3a6130a000000542980350000000eae4008e⟩,
  ⟨10000508263,104480,33,0x2cdaf850f0000003039df4280000047f275cb90000004bb84fab4000000c3e32c030000003788ca9840000066b691e1d000000735ac711c00000114a9161a00000020cc433c0000000baa4f9920000008fd83c8ec000000ec2ad7700000002e7ab3514000000952ab3fb0000004d68a9df8000000dbe88e420000007a991fc20000000f3a47b0f00000035189e9e000000153f07621000000254a1a57000000342e868420000003038157ac000000bb7046dd000000356a90c00000000c56a273d0000003b988762c000000d0661b040002967f6a040f4015e7d40ee0d550000bdd13881b340000009d700648⟩,
  ⟨10000027783,104481,39,0xc47677ff60000002bb8dca2c00000167e771c40000003ce8549f0000000902f4d9f0000003c58d30a000000097b34bd200000038f8d088c0000016463391900000037d8cb014000000ba3320ba0000004c4ac6eb0000aabca6f19800000009fcbc39e0000000a2310de300000055a9be2f0000000caa2e78a0000001fdab974c00027cb1b0dd54000000224936684000000fa70d35900000072ea31d7000000085a0b96000022dddbb2c414000000cb609e230000004a7920c9c000af076e476760000003b9819334000000aae2628d00000041f816d4000000117ee4d88000000212a119ec000000a2aa3ab700000024ea0d508000002d2e831970000009239867a4000001526816b0000000413a02ce80000007ea00513⟩,
  ⟨10000147903,104480,29,0xc82586a40000002edae09a4000000f9277b82000000254a5a24c00000152e95b6f0000003bc95583800000134614d6900000026394d9e8000000ccaf30a10000002b29c3e1c0003647f29050600000020d8bf468000002a3e8e87b00000042c839c140000014ce4e6a80000003249b5534000000f6a2d3c5000000b91a317480000012566c2e100000034192d364000000ba22a7bb000000f6582845c000976e6b0825900000042cc1f5a0000000a5e64a9d0000003a5c125f800000089ee3c390000003cea0ec880000033626171a⟩,
  ⟨10000207963,104480,25,0xe12f896200000069095dc9000000138e554ba0000007e9bd003c0000013ea53df10000002f3a4cbb000000131e12e2d000000251bc563c000000bb68fafe0000ebbf0a3c868000001b570e1bc0000002d9c385dc00000168e2da4e0000002ea8b1c600006b9eee4c6be00000022ac2ac6c0000007f6a8cd9000000326c980e00000013eea5e4b000000284b935940000008c6e20d800000022e887a9c000000cb6218f60000004faa00d00000000c5e2014c⟩,
  ⟨10000237993,104480,25,0xe9658586000000227be15cc0000028e2778cb0000002e88cd008000001b1a71f31000002759b47a3400000104ed0d2800000054b9c2f18000001b0a7054a00015096e837f5c0000008baec5b800018cd8ca301a80000010a62a6780000002139a0cd000000230207097000000254a17ce0000000b9f25e0e000000288993608000000b26a466d0000001fda0f100000001e2e22bff0000103708076d8000027e0601b4c00000054f985d0400000081e60297⟩,
  ⟨10000268023,104480,28,0x317be3470000000b1f1766d000000263a5d698000000d8ad72d5000000cc9cd5f140000017d2953190000002c9a5478400000238614b6b00000042e8d257c000000f3a32a9f0000006899c30dc0000007f730a430000006418c2000000000a2f2e3940000003f5ab3630000001c12eb73d0000007f492c9a8000000e126aa990000001f88a0e3c0000016ca055020000003b6893ce40000010b20430300000020c88fa680000010be8368000000023488a91000000210f21c31000000957886c7c0000010be60cd5⟩
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem checked1_336 : CheckedRows 100000000000 510510 10000000000 63338216280 xs1 rows1_336 :=
  checkedRows_sound (w := 104481) xpos1 rule1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def rows1_360 : List Row := [
  ⟨10000427413,104480,31,0xe8a3707b000000378859e04000000ea255ecc0000002c7ad5d80000018422347fe000000bfa8d0a74000000d0613985000000dc8b4ca7c00000a1429223a0000004c2947c64000006bab30e6b00000053093ebb000000129aaee3b0000003c68347640000008326c2dc0000002138aeb64000000f6a09fe70000006c6c27c0800000088629d130000002cf8a52000000012ab2842500002ff1b81ec740006830f6276070000004afa9c034000000aaec6f4b0000002668199d8000001187065680000042f580ede8000000e6e63ad00000004f1c89b340005f09a26032d⟩,
  ⟨10000457443,104480,28,0x23c3a63f14000283ed6784ab00000054b860a1c000000fda574f900018493485b95c00000159e9630d000004da2b57f2c0000017971507400011c31c9d305400032a23e745ef0000006c6b5075800000157a541820000003fbb4b16c00000142671b3400000065dcc4a980000009622fd3000000021fc3b644000000be60d9e400000028dbb1f6c000000c5f2c1bc0000002d5aac45c000000fb6484650000005ab916164000000a2a63ae10000b80eca0e580000000836a389300000032a88ccec000000a4e01055⟩,
  ⟨10000037023,104481,27,0x7e21920b000000260b64728000000df618ba300000025eae2270000000d5ab75100000005ae95ca48000000a5e770f40000005798dc2d800000094675cba000000366b562640000016de33b6c00000035c848770000006c7711ce6000005a05c32a5c0000037deebceb0000002f98af1f000000150a4b4c50000002e4c2aa7c000000d070a5d1000166c3a8a46f80007ac37226d3a0000004f189acd400000150a26678000000639a196a00005d306a254ae000000320888b34000000bb6207b0⟩,
  ⟨10000067053,104481,22,0x227be18b0000000e8a1831f000000d35b5dfa80004831ba37348000000495c545c000087ebe23471e000124db2a4bd3c000000b960b9e5000000245c287b0000001b6ec97c70000004d1ca0b84000000c0e682b400000047789de4c000002afa271160000001fe917ab8000000d424588b000000281895994000000d8a24c59000006d2880a6fc00000335641fcc0000026a8907c38000002272412da⟩,
  ⟨10000187173,104480,29,0x11bb4ad94e20000004f78640d4000001b5678e73000000411b5f94c000001532178c000000020cbdc4b8000001b8e1704c0000002588d3ed0000000c2e14b1a0000002c784ece80000026933034b0000004a1c3f06c000001bfe8dbe000000075c9b2dc400000513f2c9cf0000001feb300ec00000120a0b70c0000007d082950800000084e0a12c0000002eab26c08000000a16099d70000003a28a57e000000138e05f3100000041399739000000099e84a340000003bcb0ffa400000093a23b51000000beab8d0340007ac06240e67⟩,
  ⟨10000247233,104480,22,0x2f995e72000000100b1761700000054f9d467000000234ed491300000024e8d04c0000000e6e12c13000000603c49de80000014eb11c020000003aacc4fd8000000eda4e5dd0000006e38b8ba000094f6d6ad7f400000045eb337c80000014262cad00000002d3ab0600000000c1a2c0b100000037bb28490000000db207836000000ca4a1dbf4000000e96240370000008acb0c874000000a1680317⟩,
  ⟨10000277263,104480,26,0x48385f300000000be7379b0000001512cdbbb4000000e12d649b0000003da8d6a14000000d8af51cc00000028584e94c00000080e534060000002949c4f400000031bed0a46000000303bb89f80000036aa2d9ea0000002f98ad1bc0000010422ab9600000028aaaa80c000000d068a6be000000311a1b4c0000000b56e658200000186bc9676c000003b3f237ef000000350a8b1800000015e6c29df00000048e98a4940005920b2023300000003aa806ea80000032b701304⟩,
  ⟨10000307293,104480,17,0xa22192770000b13b4b5eec8000000a5e940320000008f3cc5388000000a061115c0000042d193b23c000000e3e0d2f50000008b7bac36c0000007e32ae250000004af82a29c000000ba22905500000093ca1a984000000b5666a3d0000003e488bbd000000428242515000000704a0723800000354ea062d⟩,
  ⟨10000466683,104480,26,0x188d719e3938000000bced736f00012b77b8473a8000000cca11c4500000032d845f0000043153a515720000002e4bc504400000ab6eb0b040000054ef9c149c000000a5e3037f00000031783ecac00000107e4d52a000000207baa0080000012924a0c90000003ed926a280000013fa494550000003b9aa505000000084e05fc400000024e897808000000abaa4fb800000040a811350000000da68294100000047cc0a0f8000000b3ea12200000dd67288281c00069fef26082e⟩,
  ⟨10000496713,104480,17,0xa06b979000000023fb659bc00000180e38dfa0000002169d7ed4000000c1a158890000005cc853dc80000011f21405000000086484f2cc000000b26f32cd000101d5a8c1d6c00000097b2bce000000044f916a40000000892653d90000003aa91399c000000ca6c11b9000000254b0422800000099e80fe9⟩,
  ⟨10000076293,104481,21,0x48fa3925400000042e95b3b0000000836164e1000000639c466b800000368f11557000000a94abb178000000cfe2e7c900000076aab8f080000011360defd00000035083230c00000097a09ba9000000393a22fd80000014c646b0c0000004e3b8e174000000f9a037df00000030b80cb700000017d302ca900022aa969078f400000156a818850000003aba05acc0000011ea4072a⟩,
  ⟨10000106323,104481,28,0x768a65248000003f32594690000002d696494c0000010beb8c6400000048e9611a0000000e6e37621000000414ad3d6000000085b13ad2000000545cc686c00000130a914ad000000263bbb2b00000021620d8b400000055ac35d0c00000150a6d5e3000000222ab3dbc000006e7f2c76900000073acaa45c0000010a6292950000003b99222f4000000e3f0839d00000025491c84800000117ea5c5b0000003088970800000008320570b0001e27e080a6d400000084e4165700000020c8024c000000255e803c5⟩,
  ⟨10000226443,104480,25,0x9593ba5977600000020cc63678000000a4e36e1800000021385753800037d86a938b600000020c94ccc800000099e128a90000002229465cc00000093a311a800000041183d2d000000135aaf46a0000003a583ac08000000dbe8e05f0000005a8ab571c0006b33ae0bca800000020daad970000000b326aaa9000000d26caa384000003263289b4000000572aa1c94000003562075340000003e781bbd00000028df05d860000008e8912c6c000001cea609e0⟩,
  ⟨10000286503,104480,36,0xf6ca5a602c4000000f6ab766e00000023fc5ca28000000c0e76b9d00000058d95ad1000000882e3697300000042c853a5c0000050b69365c0000006c68cb67c00083da5b1137a0016a5ed1c44cdc0000008fed0f060000003249416d0000000d0aefa5b0000003f68bb818000000b1f2e726000012f7b93406c000000c462b7e903522622eaa0a7c0000009aae7a1b00000024091caa800000165226eff00000049799801000000159e85da40000004bbb96e680000007f6449020000005ab98f91c0000007f663b2800000020da8e1300000017364356100000053388b3e80000008d242643000000254907af0000000f3ae12e40000002ab98354800000115a80385⟩,
  ⟨10000316533,104480,24,0x22ace1aac00009db76385c60000002e79e0cdc00000124637b4c0000002759daf2800083cbaeb230c000214863a3fb58000000b964f69200000022193ad44000000aee2e28d000000342830e940000014ceeb6390000028d08abf380005328224a98800000063bc26b0000000091608d880000022a0b1f2bc0000010be06e8300000050fb17c50000000fc22517e000000429813f2400000153244c6c00000053db1197400000270204338⟩,
  ⟨10000346563,104480,36,0x1eaae1be2700000000c8337e2700000024085edb00000074b6565370000004a4ad9030000000a4e94dfe000110328952f0c000001bb67408e000007116ccb04c00000373b11b56000000351b45a9c000000892512120000005789c400c00000093ad09120000003508c121c0000025825019e0000002038c0098000003136ecb5c0000002fdc2f68400000081e8bcdb0000002cf9abb34000000ec22a59000000da0a826480000000836294750000006ff91f6f400000220a27d490000002eab9a604000002eef25c6a0000014bab8e8c00000060e2a2dec0000004bba8a918000000d5a41f2c0000013b5a06af4000000bce01965000000554901500000001532603c4⟩,
  ⟨10000468993,104480,28,0x46eae5194000001517187be000000384960e8000000104e1677900000382bad7dd40000008bad5d1b0000004f19d66c40000021e2350fc00000030fa46398000001552511960000007e9a42388000000b332ffa9000000342bbfb3c000000c2e2eff20000002229bba10000000c3eedfad0000002cc83590800000318f0d03e000000351c2d2cc000001c424ae6500000046da26aac000004ebec6f78000000497b97fa40000052df25a020000005b2c15bec0000012aa0551f000000266a0ee10000000be6c06d7⟩,
  ⟨10000499023,104480,28,0x2e48e10240000015da97d19000000d1085e3f800000085a972560000006feb5a470000001d1e75c560000017d2bd535400000097a153d4000000bae8d0e2400000117a138ed000000204ac8bac0003b2bfa322d0000001abd8c290800000093acf492000000270b3a4780000009162d1b900000069f8acf2400000080ec6bb9000000e51a9a05c0000008aa2628f00000035d99788c0000030e2e5601000000b72b8ebc8000004d5b231260002993d8c8c404000000c0f2199a00000103bc054700000013c600a3d⟩,
  ⟨10000108633,104481,37,0xdf67944300000028bce42d0000001af2b8af20000003f6ae23c400000144217a52000000240bddf10000000e261717800000027e8521d4000000a36538450000004f194b0f8000000902129170000003e18c866000000104e117640000b12d3945cd400001458ad171a0000005608c429000000084a508950000003cf83f8a0000001426eb82b0000002d982c814000000b3e8a76d00000033cb26714000001f2a4724200000034181a85c0000016baa5a480000007b381664c0000031be4577f000000227b151180000009d6650b500010c17fa13c04000000ee624e38000000434a136d0000000df664c2e00000027e911b68000004a0ea251b000001d0aa062d40000033da61855⟩,
  ⟨10000168693,104480,33,0xfc239112000000605862680000001472984530000003a8b57590000000b5a158db000000885bd5268000000d8b34dfb0000009ff95326c000000cfe5477e000000957851a1800000097a924dd00000037b9448dc000000b1e90b1c00000027fac0ac80002bc2feefd470000002c7a3bd4400000085a0df8100000080f9b48480000010e28b0a3000000663ba75a400007b0fa49a730000003dac2691c000000a5e2939e0000005248a224c0000009820806500000064ea95f640000011870544800000040aa120b40000007f6245650000003f690b3bc0000016ba016d3000000b2a9841e4000000fda8013a⟩,
  ⟨10000198723,104480,30,0xc098e2f400000009fa98b1300000054f8e15b80000016a25387f0000057c594b3bc00000093a72cb20000017c184a8c000000ff6a526f40000002c0bc9968000000e9e115ea000000abea4176c00000125e103ec00000030f9bdf1800000120a8e56b000000320caf1ec0000011b60ad7300000035ca2a0700000014ce49def0000004299a1a00000000fb6071a4000000254a97760000002042c533b000000216a13d0c0000010b303bdf00000027f80ca3800075c8ae6325500000052b90890400003731e8182700000028b881f5000000160720733⟩,
  ⟨10000228753,104480,29,0xc7a1790900000021fc5abbc0000013b256946000000213bd9d300000012d6362e9000000393b572900000037b2d3a180000032a594c79400000099a91224000000356a4426c0000016ba6fe5a00000036fcb880c0000009c20e1bc0000002b2bb0b4c00000117e4bf720000003f0a2d568000000926ea5d70000e67088a68e80000009c2c91960000002cab9ff1c00003b04e472e300000046589a9e8000001d2a0647500000021fa177c40000010bb05bbb000000281a9592c000000c8ea485e0000002f3a09388000000952c11ff⟩,
  ⟨10000348873,104480,30,0x27e9645000004f14aa98af80000002709e10b40000062fe75f22000000267951ebc0000021827402700000037e84807c00000113e9147a00000025184314c0000015b22fd210000008439bc3e00000014260eef60000001fac353a8000000cca2d0060000005769305d40000022decadf900000029792a6e40000007fac9cfc00000034eb253300000013ee485b600000024ec979cc000000a2ac4ee700000028b90d8bc0000014eb0302e0000171d490be8c0007f389e019a80002063a598291000000155660a000000006128019d8000000b92a01a5⟩,
  ⟨10000378903,104480,31,0x4456b9037000000afbc622d4000265d9237bd30000004fa95d344000000b2a17236000000923856b580000048be32db60000004569480b800000138e11e9400000212acc7184000001f66317e60000002d9b43ff40000043832fa9b0000001fe8be31400000114aedd7e00023af4b8b5ff00000009c20c197000000906baea380000007fa8a9ee000000a85ca9ad000000080e29ab300000045fa1bdcc00000b8eac5d4d000000495911bb0000003422a45ec000000a5b98e94c0000024828304900000037b80c09400000133662c7b000000366a07784000000a16605c2⟩
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem checked1_360 : CheckedRows 100000000000 510510 10000000000 63338216280 xs1 rows1_360 :=
  checkedRows_sound (w := 104481) xpos1 rule1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def rows1_384 : List Row := [
  ⟨10000473823,104480,31,0xb02f92a30000004659638080000007e2189e20000002dfbd9c1c00000c6cef50470000e256c9513e8000001532b18c60000002bb94403000000080e4faa60000005409be3680000010beaf3300000010cb83afd000000266eae71e00015e8058b700c000000aba2db9200000047a92d0dc0000023ea8a7d70000004f582613c000000f86c793200000049191c7b800044a8d2e63fb00016cf82897eb000000231aa53e100000027098e83000000084e033d500000053780c01000000168e62e2d00000063990abe0000000f86c144b0000004fac84c54000000b5b004d1⟩,
  ⟨10000503853,104480,28,0xb03be46b000000268af897a000003285bdceb800000087ef6c500000005ae8d64d0000000f1b3537200000037ecd4c98000001f2a73de400000058dc4d6c000000113ed1319000002a9cac302c00000162a303a90000003159405180000009c26df5b0000002939b4fc40000007ea0d39700000048eaafc800000016222b8bb0000003e9bac8340000009facaf4400000053f9a5f140000011c2c8e8c0000001f8b2301c000460552284ca000000329c18b58000009b06659300000003a78861a4000000da640caa⟩,
  ⟨10000083433,104481,24,0x4f1865a140000016f678b920000004c79e13900000011d2372fd000098498bdb9640003963b27333b000000419ac8db8000000dbe318b600000096f9382240000015e24cb120000002518b09d80000009aa4b94c0000009c0a2df380000019d6ea2d80000003b6c26d98000000d76288bb00000073ac1d01c0000027270675c00000026789770c0000010baa4bf900000028b8116100000008860451a000000839890cb40000016ca61da3⟩,
  ⟨10000113463,104481,27,0x9d73954a000000221be5010000000e12391f20000003f0b62930000001966b7aef0000002c79da3e40000008d2962450000002df95879800091539ef306c00000032a8baae80000009d6ae363000000393936afc000000ea28c19b000000356c300f40000014ea0914e000000240923ce8000000a36677cd00001971ca1c9100000012d6c6ca90000006c299a618000000a0706555000115197917480000001532427eb000000266987fd8000000a36c1b00000000285906148000000c5e21419⟩,
  ⟨10000233583,104480,31,0x1bfe378f300000032a8d6b5c0000008121572d000000224a4da0c000001e86134d80000007b58c9bb00000007eb1213f000000329c4200c000000aee2fd78000000554c3e738000000d730f91c00000037e9ba0280000013364e0620000003b6bb41b4000001f4eccb4700000040aa2a45c0000012924926c0000013b99244c40000012be28c31000000b19922e1c000001c966898400000033ca1b3a4000000e2645f5a00000038f81780c000001246a5d2800000037e894680000000be664cb3000000213a92c58000008cba02eae0000003e9989a48000000892617b2⟩,
  ⟨10000293643,104480,26,0xa65c5eb08000042a425786c0000009ef85cf20000001346771280000003cfb5114c000001256f3cd30000002fd8cef58000010492f39a6000001184b4af70000707acaf257f000000288a46eec0000015b2b169900000083c8c42b8000011d5650e9800016d04093cb840000009172ed5a0000002bb8b176c0000031be6b39700000021692bd38000003a42aa7ae000000851a23af4000000dee082d800000055eb8eea4000000fc243aa70000004fe90bab800000231a20d19⟩,
  ⟨10000323673,104480,33,0xcab3941c00000070e8dcb0c00000114af6ed4000000267ad6c1c000000b7e555640016541849d4ea0000000c56f4a6c0000003899d28b8000000f1a340170000006e3ccf220000000caad0e41000000852abd3080000016460e32c00000033c834cb800000340a0c9c900000038982f7a80005c2ea60b8450000003249adb100000021ce4b56400000027e82cc80000000d5a2b31e00000046eb2ac14000000cb70aa420000002bb829c1c0000015b308d9000000050f81ca30000000d72270bd00000042ea9a5f40005e83da45543000000231c148900000009020474000000023fa8e41c000001712e1db7⟩,
  ⟨10000353703,104480,30,0x354e1cb603d400000147af7eac00000060595e294000000b7eb63620000006a79d172400000083673d1500000033f8ce2880000015da3306e0000005608cb89400000159e12d3d0000041788c5cd8000000a12512020000002f38c277c000001a7a4f22e0000015938b54bc0005e1846e9f4b000000c6fb270980000047f2695410000004d48a52200000014ea2920c00000028d82178c0004be7260769b00000026381d2c400000159e46daf00000096f99aa5000000097a8688a00000020db92888000003c2e8245f0000011f98858d800000430a801bb⟩,
  ⟨10000392973,104480,18,0x20c8649e400000153258ef1000000308861280000000a5f17be80000002848d53380000019e2747e800000025eaca21400039301af2183000000227c45ed00000013ee90df1000003543b34b500000007fa0add6000000554c1f8500000009fe67d200000004aa89e9040000054d667120000000402a02bdc00000107e0088c⟩,
  ⟨10000002583,104481,32,0x25eae3d7c000000aee788fd000002289b61cd80000012d6582aa000194d5c8609c4000001066777c40000003a58dc744000000c1b358d7000000293a4e0080000018b6b34700000006e694a8d80000008aa72a1500028d8c5947bcc0000008d2efeb900000037b93e830000000a2e6f3af00000058893293c000001f2a0c9a70000002ea82de8c000000f1a8ae690000002d38aaf4800000456f294d600000096f9252280000013eb092790000002d9b209a0000001606c555b000000393a9543c000000aeec465c0000002c7a0fd58000000bce428fd00000032aa88f78000000c9a21c6a⟩,
  ⟨10000032613,104481,19,0xedab971d0000002f3c645600000016ae17e0900000073abd0c64000000ee7142400000006f3c4e8580000008323125a000000369bc41d8000000abad0b1a00000046eabfd3400000285e8b1900000caf3dc282640000013eaa9d000000003edaa57d0000000b4e0905300000042e81537c0000012b284016000000320a01a1000046d5a6801ef⟩,
  ⟨10000122703,104481,25,0xb2a58e2d0000acbf6b5ebd80000033fa976e300000023fb59cc4000000b32f48cc000000d98ad11f800000120e73ff60000ab012b4b58000000c4be322ba0000002cf8c133c00000192a6da5d0000002a892e75c000624d66898dd000000332b2425800000115b0888e0000004919a11780000011d207de300000041381ced000000104606ff300000023181487c000000f9222a89000000483c08ad4000001247019880000f04d78861b000000088660bb9⟩,
  ⟨10000152733,104480,35,0xd3a383520000001fd95df60000000cfe55dca000000678a54bac0000012867321e000000326ac6994000000db290fac0000002a88bf5a800000124a4f9d50000002278be5a40000062cece2530000005428b74d00004f0ce2ed4170000f5ba78b17bc000002866abdd80000002518ad9ec0000007fa2b5930000003088aa0ec000001336a99330000010cbba4568000003362a7ec3000167ae0a9eab80000015ca06c4800000020d8154dc000446db6052350000010adb123fc0000013dea48810000002e78112f400000231a440a80000004afa0fd3c000000cf2c3d7200000052bc0df400000008d262a7d000000713c8778c00000303ac1ca0⟩,
  ⟨10000272853,104480,31,0x384e394b90000007838651dc0000009fed89280000005ab8e1cd40000009fa7869f0000002ca8dd4c400001066a16d5c00000037da586ec00000113f33f090000004af8cd940000001fa6f35210001c87e8948b3c0000038aa2fd41000000842aba1b4000000bb64c83a0000004119b18b00000014c22ad59000000923c29808000000d8ae951d00000053d89fd10000000c5ec7dc80000002df81bd180000009c285b720000003fba151c4000000982c39cd00000031590e6000000010e3036590000002cfa058680000012be40a3e000000f00a815500007717dec0228⟩,
  ⟨10000332913,104480,37,0xa2eb88710000002eda60460000000c0ed799c0000051b995e50c00000359f378b60000023becd9070000000886b63ef000180cf08570dc00000106694dd1000001656acb96c000000b2a327b3000000222bc62b8000f8ec4e50065000000a7383e39c000000eaacd872000000288932ef00000010822c082000000429c2daa0000000a0689833000000c339a3a340000037a2a7ba200000031ec9da740000013ea673eb000131fe7b9af1400000192b06aa20000004e3a1a16c000000836466190000004a6a98b04000000eda23cfe00000020798efd40000051dae2f8200000027088bd940000038e642b5400000046580966800000e9c2e1c8300000042ca8527c000000d76a13f8⟩,
  ⟨10000362943,104480,28,0x2ab9631f800000120af7e960000001fe8dea9000000acd654b7c000000ccbc4aa840000010be1221c000000332c47988000000f9b11dd80000003239453e4000004fa3114a0000000ebd9c16a80003b9222ce9da00149be51b3a06c0000011d28e2e70000003b6b316c000000168e2bf740000003a892eddc000001c772b8010000007b5aab67800000130a2a75a0000007d1ba61f40006b1242e90bc00000022aba36d800000da7e46d32000000537a113fc0000009fe0299c0000002f390840000000153ee0906⟩,
  ⟨10000395283,104480,19,0x349d5a184540000002519e033c0000010be16cb10000002349d90fc0000008c6f460000000074394af50000a8faea1272f0000003ab8440c80000007e22f9a20000003f6c2e518000000a22099e90000004fa8253f400000212269457000000761824660000000dbe28ed2000000297a2271c0007a1a8a06683000000e468930e0000000da6e3587⟩,
  ⟨10000425313,104480,26,0x2f38dfeec000007a32578b90000002668da1a00000033da365b8000000369c554f800000114b134060000002aeac23c8000000aeeee67900000023f834f0c00000085a4c3ce0000002349b097800000081e2bbb30000003238ab824000002c32a9fab0000003aa8268e4000000deee8d6c00000850191ff280000027166633f000000ea5c90fa0000000d7203889000000b22c0d880000000ea26341500000053798b100000000e3f02a9a00000021f90544400000087f20c86⟩,
  ⟨10000004893,104481,23,0xeda77bce0000002d9c5b484000000edab698d00000899c959b4000000087eb5318000000378bd234c0000013d6b2de2000000281846000000000c9ab15fa00000047a93e304000000e3e2b4fe0000002ed92aa1c000000c468a584000000212ca880c000000caa87ec6000000315a1dcec00000143e06987000000234819b74000001286e51e80000002d9810b5c000001cfa61f3c000000216b87064000000a2ea1ac8⟩,
  ⟨10000034923,104481,32,0x58a9e51fc0007d33ba19046000000add962e10000000d9ab7ded0000005b785ae24000000da615e0d0000002d5cd1fe00005b9d06342d3000000326ccd56c00000083271bff0000004658461dc000000d9a30a0000000095aa3eb4800000328b0fa1c0000003159375c4000003f4a8b6100000002b2a23db400000152e28ede0000002ed91b0bc00000080e0692400000050999447c000000fa704e720000027d29112a8000000b024427e00000022eb101f800000088683d5f00000032a80cf5c00055659ea2e880000004fea87140000000b026175500000070bc04388000000eaa01036⟩,
  ⟨10000155043,104480,32,0x36fbe4ac40000012e275ea500000084e855cc000000085af56c10000003a2bcfacc000001066b39ba0000002bb9c2364000000b968fce2000001c948bb22c000000bb62e9a60000004ac836a540000015568d6ce0002cf199834eb00000049764b8ef0000006c6b2df94000000f76cabda000000324ca9fe40000008c709f5100000028dca5988000002843295aa0000022bbaa302000000147a088de0000002f3b9eba0000000db245ef600000046ea970c4000000fd6a51e20000002d58142dc000000a2e848da00000056ca8f148000000e1282d8d00000025190b3f8000000a0701f82⟩,
  ⟨10000215103,104480,33,0x87ef9103000000873b5b6e0000000d0715d8100000061785452800000097a13e240000004d684f2d000000384eb3173000000878bcc2700000013125281100000042fc498e000000246e523de000000297846f300000010be70f4b0000005378431f80000009fad089b000000297c40b8400000306e0da35000000b27b2c3780000014c709beb0003cc73bc2286c000000ec207abe00000046eb1d0a0000000f6a47056000003d9bc1b2f000000126a4558300000092fa1419800000152f24e77000000251a905a4000000a5e03ce70000005bd80ecfc0000023ae22a1700000055a987c54000000c1ac0a8d⟩,
  ⟨10000245133,104480,25,0xaaed83fc0000005559ddd58000015ba2161020000011cabd3a54000000bf612a290000002abbc2de00000007ea30ae1000173f75a411280000009ab2ef2500000051e93aa040000009528d61a00000035cc344cc000000aa2acf3500000022e831338000000a132b6ef0000002639ad10c000000da62aad4000000288ba92dc00000143f08df3000001491921b2c00000114a457cf000000dc1b944cc000000cca2391600000172b98d518000001312c1156⟩,
  ⟨10000275163,104480,22,0x1bdbc6c6232c00000664af8194000000567ad66a800049ee96940cd000000366ccf428000010a9eb28fa0000002948ca368000001cb2b17cb00015c78c83da680001173824ea2100000039bbae514000000f3e4b8090000003038aac8c00000204b2a19a0000007dd8a7c640000008930916c000000311821d44000001bb6868eb00015a96ec96c28000000bce2275000000037b98669800000081ee159f⟩
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem checked1_384 : CheckedRows 100000000000 510510 10000000000 63338216280 xs1 rows1_384 :=
  checkedRows_sound (w := 104481) xpos1 rule1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def rows1_408 : List Row := [
  ⟨10000397593,104480,29,0x12aa3931a0000002048e3118000000b66d743f0000013f7bd9bcc00010f51a15f470000009efbcf15c00000252e73c500000003ddbc94a8000000c0ef14af00000035dac2fb8000000ec2f0bbc0000004fec3e8300000016ba2f3800001f813b9b94c0000002726cddb2000000c53ab6530000000a36eb3ee00013046fa9ec60000000f7685cc50000002168138500000009fe24c2300000020789254c0000015ca642ba00000294090f33800053264ec2bbe000003d2580ae5c0000067fb213510000002c0802c840000014c60026f⟩,
  ⟨10000427623,104480,34,0x254b6547c00004860a39388000000e5bc62d0000000153eb84ad0000005608db7c000067089e3686000000055a9d578000000100a14c9e00000027e84bbfc000004ae6929b20000002219c2a880000009268ec0c000000317bba3900000015da0e3830000007138b4344000000a360cfbe0000002ab8b39dc000001af2ace370000002f9aafb380005bfbaa2bcf40000005e1ca7dd0000000caae9ded0000008289a71a8000001046283ff000000bca9a088c00000097a06beb00000080789adf8000005d4605f2400000044d895ebc00000099e0304900000053398a890000000d0a21fdf000000617b042ec00000104260253⟩,
  ⟨10000037233,104481,23,0xc4698f3d00000055ec63c5c000000ec25748a0000db6428d5740000000832151fd000000530a4a29c000000e9eb2192000000249b477e000000126aeef2c0000017a2a3b05c000000d72cab3300000041f929bbc00000113f29c90000000e469263c8000000a36c725f000000326a9b280000000bf626c940000001fa80f568000000cfe439ca0000002b2b06c5c00000125f21ac3000000477983e88000000a5e60e96⟩,
  ⟨10000097293,104481,34,0x518adb3240000008c696c7e00000080195a30c0000007e2b45940000005fdacc67000000365ed2f0400000038f84b408000000c9250f3e00000021f8c27e40000015ce101d60000009208bee0c000001d36ae6b100000046eab8f50000000952ca80100000030682806400000104689e810000019b3ba64500000007eb28d4c000000306b9cd6c000000a1706bfd0000007ec89832800000089205f91000000648b16048000000fda04ee50000002f3b92b8c0000012be649e40000029c1891368000000a2e2447d00000027ea904a80029e5dbac35430000004f5b0cec8000000b0241bd70000003e6a06ba4000000a22219e7⟩,
  ⟨10000127323,104481,26,0x2e896556400000120a7874c000000254b5ed6c0000012d6175d8000001953b5c848000005f563583d0000001feb53d0800000311f34491000000369950cfc00000157ab41760000003e78cb64800000085b128ce000000267bc952400000203e123af000000530a482dc000000a52cdcc6000000284ab608c000470ee30c91e000001184a319f00000035c62b5fd0000001f8c22a2800000114a4825e000000267a1e23000000126a855710000002d698999000000176ec05e8⟩,
  ⟨10000157353,104480,24,0x44fce299c000000c5657f3400015a9359db94000000131ef664d00000023485470800000084b14f9600000053194d08c000000a5292b9a00013e38a9432b400000581e50821000106425b30d640000010a6ebd31000000414826c1800000084a887450000003bcb2035000000080ec777900000036299b5b000000126a461d800012d2e4c186dc00000083205148000000470b0ce34000000b2642a5c00000036c9099680000018b6823da⟩,
  ⟨10000277473,104480,35,0x1a0267913800000036f861bb40000009fb37b9b00001f2cb8deae000000496af764c0000003f0b5721400000135a95b54000000281cd2d84000000f6ab3ec800000022eccf34400000104e332c30000002cfac3de000000364ad07dd0000003e7841aec000001f770f7b90000dd0b88bd8300000009fe2c8bf000000518b2f0800000024fa8ab3c0000004e38a85c400000084b2a0a40000017588262bc0000015e688d4000000051ec22dc0000000c1a68524000000281b1ef2c0005d4dfe078f70000003b08990b4000000c3e061a6000000a9ec118d4000000cf2442e2000000a85b89bc800000100aa1f160000003a5b05c90000000acb20d87⟩,
  ⟨10000307503,104480,26,0x37e864930000004e32b74b90000003ce85b65000000098e75d7500000045fa50918000000a22b2d040000006c284a544000001cb2325f0000000203ac5afc000000812d0c9300000095f9c1a30000005c7f302e90000db0e6a3768c000001fb2ac78d0000014a3aacccc00000126a29fbf000000542ca51000000012b2085650000384dba9f1ec00000177225e7a00000027ec128f0000001106a4757000001931910a64000000c3e225b000000041988695000028d9ea60631⟩,
  ⟨10000429933,104480,30,0x20c96389400000157a18d660000002638dccb80000017f736e8a0000004078dae3c000000fc316970000000dacad496c00000126a74282000000267ccce98000000c0e5327300000023f8cacb40000016ba31dd10000002ed83bb7c000001db70d9580000004a6a2fe100000014ae0ba5c0000004a182c61c000000f760ad540000002ae9a6f20000000aaec88680000002caca1d9c000000fb627ea00000008d0c1ae28000000f1a85cfd000000245b9376c000000ec203abc000000452a8e760000001552638f500000020790afc8000000fd6c2732⟩,
  ⟨10000489993,104480,16,0x743c6096000000117ed640f0000015e6bd116000000089ef0b5a00000047a8c20e4000003ce2ae5e30000003c581f7a0000000c5667a0c00000093eb1e56000000093a0596e00000028a815fa40000013c602d230000003fb887b0c0000007e281a1700000032d805a4400000088680cb2⟩,
  ⟨10000009513,104481,32,0xfa236c64de4000000cf217cf700000037d85e2b80000008925748c0000002e88da5fc00000264e760650000001f8856b00000000c2ef5a500000002c0cd5860000001312343f000014d0e38cd92800000085a32f010000005108c5b14000000b660f9580000003f5837c680000009626d3f800000139aab26a400000207e6c0900000007ca92dd10000000a16ab62d000000263ba9c7c000000c5709ed00000002c9926a68000000c1a27c2d000000b8489d310000000a2ec6c9700000044d992670000000e9ee408e0000005c698de4c0000013ea025cc0000002df805900000000ba2e0c79⟩,
  ⟨10000039543,104481,24,0x2cfce310c000001136976400000016209d8d88000001c96357bb000193200954930000000bb614ef90000006c3c51f78000000c9a13a010000003ceccd244000000aa2b27db0000002588331ac0000009622c743000000612b2c6a8000419a32484f700000032681c18400000246f25ec90000005608973700000015566507f000002774a90b38000000832841c400000022e98cd84000000aeec24fa00000067d887420000000df72070f⟩,
  ⟨10000159663,104480,29,0x99a591e80000004ac861b1800000084e186690000002d5860d80000000f1a98140000000798cdf788000001052578ee0000002f39db94c00001043e75d6f0000009c8c4ca00000000c221303f0000005678c987c00022d1ced1f4b0000003c69448440000055ba2f02600000032daba04c0000010524dde30000004a782f1600000013ea4b0010000003e7a2bc74000000b9eaae89000005fc6aab6740004fcd632997a00000065d8a45a4000000ef308b3100000024591e100000000f8686f450000002d3894744000001b1a41685⟩,
  ⟨10000189693,104480,32,0x959963f58000000df6187df00000020cc60d540000017eb172b60000009bd95b1e0000000db2b4fbf00000306cbd3128000000832545980000003b99505700000041da13d1d000000482c4b8d8000001246d251c0000008d294912c000000a36d14970000011188c4234000012b9e103fa000000297c37958000000f166d4e400000036c9b3880000000b666c1ab0000002d98aabfc0000013c609ccd00000022eb209a8000000b5707ba3000000777818738000001a06260c3000000518b97774000001b5644b3f0000002f998d4b0000002feae1d280000003eda01938000000d4280644⟩,
  ⟨10000279783,104480,29,0x88af8dc60000006e9bdd990000000d76572c1000000254a5c5b400000084a1710100000070b8598e0000001346765e8000000482c56b1c0000008923433000000053fa4e05c00000088a334b700000026684ae30000000d0b30ced0000002abb42d90000000cfed09ce0000002608c1e200000018ee0f3930000002589ba2a80004e54aa6afd80000005abca71ec00000088ae9a69000000216819b40000000c5e45ce8000000393a920b4000000a2a6407a00000020488fce00000009520073c0000002e8a01470000000902a015f⟩,
  ⟨10000309813,104480,36,0x4bbc6529400000102af8caf000000258ae14d400062870eb8229000000213ad75b000000081e75a270000007b59565d0000000dee152e0000000549b512cc000000b2a33fec0000004c2aca2400000008ba724a4000000414b4790c0000016f6919240000007178c5b080008f15263168a0000002138bf2b80000018c2cd90000000073e8b3e980000019ee8b2bd000000b22a2a4d800000099e09b8e0000002d38a6534000001516a74a300000020491b45c0005556562504f00000024eb0f974000000b96433fb000000c0388cf3400000143e0298c0000003aa987558000000eae20d450000002fdb833840000056f680857000000680800edc00000350e0036f⟩,
  ⟨10000434553,104480,43,0x7fad96af0000002ccc63f5c000000f6a965ae000000245bd5a68000000b023563e00000094b85511000049fd0614f4000000034e8534bc000000f1a34d010000002c99d1ec000000246ef40690000002a894ec2c00001314e1313c00000051884ab280000021263292d00000046e8488480000013eab1d7e00000037d846bb8000000fa67121300000042e9c3c880000008d28f8b9000000d9bb3ce1c000001336cf23700000077783a4e00005be8da0d1db000000a468b35640000011eaec68d0000002e892b62000000084ea944e0000003e4a237140000050ba088610000003e4820cbc000000deec80ef000000224b1fbd80005f5646060900000004fa91472c00000104e4481b0000004eca906280000037eea3e5c00000020cb09ab40000018e6e24720000006ff987ecc00025cd1a0170c⟩,
  ⟨10000464583,104480,22,0x2e5e9e2cc8000001e9a58811000000434960c18000024b3e166730000004139d7a04000001646554cd0000004208d2540000000baa12aaa0000003e98475f800000207e90b760000003e1ababd0000000c462da370000003a8923d3400000123a488540000002888183080000011ea85eef0000004f1896f7400000147222460000000231908ca80005a90870173d000000245c016d0000000a4ee0405⟩,
  ⟨10000044163,104481,18,0x3aaadf7d80000012be1786f0000004bbb58eb8000012406d22a80000002078c6c80000000d8a519dc0000002458c000c0000009c2afc3600000046e831514000000a5e8c46b0000003a2a237e800000176ea605100000022eb12ab80000009820436800000021f88f7cc0000008aa83591000001751904c200005950d2010a9⟩,
  ⟨10000074193,104481,28,0x24596184c00000135257b97000000470a5e760000000b2636f25000000221b599980000011de94c5e00000026a8524ec0000009827481f000000222c4e09c000000d5a133ac00000065d8cc50c0000010e2325a10000001f89c685800043fe3e7118d000000578cc375c00000120a50d08000000284abbdb00006f997a0eba000000039b9b64b8000000c8f2b8f10000004a6920540000000d5a67d1e0000002138137a800001425324d5b000000477c11d180000019c6245d40000001fab10d0800000359e610dd⟩,
  ⟨10000194313,104480,32,0x3abb659f8000000f163888a00000046dadac7c00028ff42357f6000000207955864000000b9e1460d000000c53b4d3b00000012be927ce0000dc1a584811400000261ab1f7300000070ea4386c000004fa26fefc000000fba8bdef4000000902cee3600000042093b028000000dbe0e9040000004c29348e0000000da68c1b80000002548ad0fc000001fa6cb23300000021fba9574000000d0a6a2dc00000048eaa74980000007fa490ad0000007a1ca25080000016de0864b00000026691fce0000002b368616b0000005e1b974900000014af03dd9000000e09c84bf80000010a640532⟩,
  ⟨10000254373,104480,22,0x8fdae42e000000494237b070000004d1bd6e44000001af254dd60000002cf851f080000010b213f0100000048394644c000004b02511e0000000531833b24000000c8e4c414000000402bb0fc40000009d6abb82000000429a2e4e4000000a12ab771000000542a2b128000000e3e0723700000029781719c00000186203c98000000288c09b0400050502f214bc00000032aa8364c000000a3620876⟩,
  ⟨10000284403,104480,33,0x8fe983620000002eab5e534000000ef2d77b20000006e69d9c5400000159e15bc0000000326bd64a8000001556552b400000037d95191c0000009c213b64000000b0cccd380000000f3a328810000032f9b444d80000015cecfb45000000350bb88c800000087eed7910000002e49b17ec0000019720ac4d0000009f9c2b1040000008128a65e0000004c7aa68c4000a736d24947d000000324a21050000000c92e7f3000013f2c8b13b540000008aaa48ec0002beab8991f88000000c2e444d8000000342b0d348000000eda427d50001404b68085f00000015e2e15db0000002cf884f40000005ba64034c⟩,
  ⟨10000314433,104480,26,0x3208603a8000000c8e776710000002dfad9824000000c7ab61a600000063b952348000000baa736de0000002139c8164000000f9ed1f6900000114ec44e200000012be30f0c0000001f89425e8000001f462fe5800000030f8bec0c000000cca4f2b100000045293aca000000117eee13b000000203c384bc0000016462c16400000139acaa5080000021ce49ead000000281ca3ba000000113606f530000006ffa9204400000083682b780000001f8988d980000017eb01385⟩
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem checked1_408 : CheckedRows 100000000000 510510 10000000000 63338216280 xs1 rows1_408 :=
  checkedRows_sound (w := 104481) xpos1 rule1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def rows1_432 : List Row := [
  ⟨10000380499,104480,31,0x13fa39248000001782ce13a80000007f73702700000037e9db20c0000035f6555320000004f185175c000001337132d80000007ca94c754000455faa31c590000002d9945374000000caa50bba00000037dc3f27400000349a2fae800000034183d6c4000000902aeda8000000308cb9c3c00000bada2da900000002d38ac3d00001072764a0b10000001fd823d2800000143e47bb100000027081e54c0000007e2276410000003f0a19af8000000dfac53990000002b2c9120c00000159e63d2500000174290b4600000016a2622e9000000ced906b6c000000aa320584⟩,
  ⟨10000500619,104480,22,0x20db651740000013c6b5ceb0000001f89d176c0000015323452e0000002fd8c1c38000000c1a6edee00000026a8b7c8c000000fb60c8710000003e78b110400000156a2b28e0000002709aae340000014ea6a4a600000046d9a6fd8000000b3ec968a000000542aa2ea4000000eda286aa00000021fc2037400000b33e679d40000002bba9bd4c000000d0ac6b330000002dfc17c5c00000089f2277b⟩,
  ⟨10000050169,104481,33,0xc82997180000008faa5e43800000123b178550000003b085bdfc00000080eb5adc0000002588d42240000007e2f47f10000004119ce2000000008c63331500000054f8cae6c00000099e52ab700000030b8488f4000000ea2f168100000032dac0700002c5699aafb2e00000047c8bb8b0000003512ecd050000003038326d8000001e0e4b8d5000002afeaacd34000000c9a6a51b00000132ca24e34000000812881e900000098689ea18000000b32267180000004c78160f4000001da204f2d00000053798f9a400000850722798000000434c87be80000010a60174c00000096fb0488800000168e8035e⟩,
  ⟨10000080199,104481,24,0x32acdf47c000000c0f171c9000000681a5b79c00000084e369610000006e3ad5bac000000a06548db00000027e85114c000000962540b4000000245a4a8340000007ea523880000002a8a45fc4000000892516bc000000a1d8bdad4000000c56ce8610000005608b335800000159e0b7760000002e7aa6d60000000fda08d62000000227a9e7f000000231ae665100000042c81620c000001cae048490000005c6883e240000009fb00b59⟩,
  ⟨10000110229,104481,41,0x214a597e00000002aeae44e0000002c669836a000000885b5c4a400000391696a0c00000023fa5a504000000902568120000015d2ad6740000000ca714f820000005b7852c5800000099eb4afc000000221bcf29c000000a36539c10000004c49caae4000000f76924580000d2b4984670c000000da610e310000002e4a435880000019e2f050e0001e9c7ba3dc30000000aae2f02500000028193902000000569eee094000000d9db3402c000000dfa8cc760000002bb9ab938000001a7a6a9550000004a6ba571400000165a4887a00000023fb9d2f40000009c2074bc0000004af81a8dc00000204244d530000003b088ea380000008d2636f800000040aa8a0c0000001aaa6209e000000222807224000001d8661a430000009b6c8371c00000081e40756⟩,
  ⟨10000230349,104480,28,0x67bce527c000004d02779f0000000497b552380000010b2552b3000000d6a8d3af8000000b5633675000001656b4d3cc0000012563307f0000002d5c499540000013fa50dc200000049a83d79000000138eadc4900000054ccb2fb4000005d9a0c797000000864831bc40000019ee2ba5600000064a92e660000000ec30b89f0000028fab2c5bc00000150a2af78000000234928670000000f920752c0000001fa91be68000000b26e6f09000000329a88ef4000000bab21d1800000032db00f9c000001286c034d⟩,
  ⟨10000260379,104480,29,0xd8a789a00000003898defdc000000ccb1743a0000002d3a5baec000555b26547d70000002a8acd4c8000001066327230000007a9cc7790000001186f049e0000003a8a3ad90000000a064dc12000000231a32a040000009264bf5f0000005fabaaeb000045bbf6ca97600000055a8a9a5c000c94d364a526000000284ca4b240000008fe2922e000000710aa25f800001c456e7d11000119fee99bf6c000a59742464de00000023fb989f400000088645c320000004c4810abc000000c0e036ed000000267b8c5b8000000a16815b5⟩,
  ⟨10000350469,104480,28,0xfa8860b1c000000fd65708f000000ea0ad1adc000001eb2f468300000039384e0f80000008aa336380000007dd847690000001976b19690000005aec42c10000000b025009f0000002edcbe2ec000000a520f5010002bf6efcb851c0000007fb2dd1b000000510a363f8000000c460c73a0000005f08ac86c000001312ab0e8000000204ca7bf000000080e48a630000002eaa208a000000143e6732000000064ac952c00000015e6e2f420000c7880a8717400000120a4174600000074da842e40000009aaa0c58⟩,
  ⟨10000389739,104480,36,0x4b89e58b00000007e29899800000044fae17f0000000c2ed81bf0000006c69de5f4000001e4ad762f00024c9ad859fd00002b2b661502e00000030b9d3a9c000000ec214b110000008d584868c00000135231e4600000033ccbcfb40000008322f14c0000002939b6f0c000000a5e0cbab000000221c31a54000000fdacc0d20000004138af28c00000507acb8680000001f882d5dc00000115a0b47800000053dba93b400000090289728000000678ca4c3c0000008ff080000000002f9a9b280000000f9226462000000689c1542000000087e84f4e00015544489326000000156a2237d000000e45b06d24000003f4b21614000000294884a5c00000168f009d9⟩,
  ⟨10000419769,104480,28,0x4c78603f000000098e3736c00000027f8dbc78000000fc236b5100000046ead57c40000011c3352700000040708cba640000008c6720ab0000003a7838eac0000068330db9c0000002aeab60c80000011b60cfdd0000002c982f09c00000269ecbb8200000020492e68800000098e4b5c300000041f829a34000000d9a6a2de0000004e391a63800000098f25e38000177fbdc96de80000008fe255830000003c5a8f91c00000123a83d8a00000028aa886080000029aaa0e1c00000063980341800000081ec0a9f⟩,
  ⟨10000029379,104481,28,0xaa69be5c3c000000b7e17db20001278d485e5f4000001966774150000002ea95c54c000001cea56fc700000187dad99b40000013eaf3b110002958e18cceb8000001462728e20000003f5a4a0bc000000aa2517bf00000052ba457882a6850696d0a0500000032d83d24c000000ea22f35100000034eb3c17c0000016baccf0f00000067dcac3d40000014ae0a4690000004f5b27ef000000089e09c2c00000039baa6d7000000087ea9530000000533919d04000000da6e51d70000004cd992eb000000084ee2c05⟩,
  ⟨10000089439,104481,28,0x3fb8e57640000053d2b88b500000020db5ca140000012aa167570000003bc8d56680000031beb32a500000054994a65c00000098ed211d00000087eac019c000000b92af49b0000003e78b65f8000000c9a4c35f00000054fab0aec000000d8ae973c0000004d482560400000196b0955c00000022291f1a80000084c327c4b00000064481e4180007d2ff666f3c0000005098978c8000001c7605b9a00000024991301800000089223bda000000227b0ce98000001646a2e42000000351b88644000001136e03e4⟩,
  ⟨10000119469,104481,33,0xa2298c440000003cf8e06d0000000d0636d4b000000461bda5c0000000926968d400000023f855f6800034bae2356360000006958d4edc00000093a33b7200000028ab4ed7800000134652503000000323ac397c00000e07270d9e00000034e8beda40000016ba0d0c30000009ce832748000000a228b2690000017a08ab90000000099a49fd0000000389aa35d4000000cfe07cae0000003a2a9dfb800000179606fd6000001031a96484000001caec557b000000828a140b00000013520471600000030bb8d2c000000347f02b2400000026a909b340000015e6221e0000000263a87f080000014c6a004f⟩,
  ⟨10000149499,104480,18,0x203ae23580000012b2b7ff30000ddd68cdf97c000000ba2176dc000000de2bdbff8000000e26142540000002a8a4a5b800000124a70fea000000315c350680000043aeaa1080000004acaa7e6c000000e12886b4000000537a21a38000000cfe24994000186f6e90cb90000000da622429000000204902e9800000099a6067d⟩,
  ⟨10000269619,104480,30,0x420c633a800000268a57fff0000004b8857df40000010b2937800000002ccbcc680000000dbe1218d000000227b43a80000001b7a10d7300000067d8c10a80000011f2b02de0000003669be050000001d0e8e70c000000bbbb399a80000015272e0420000003179b03c000000107eeb61f000064d5b9ad3100000f87166a6f2000000284823dfc000000c22286b10000105ae89f8c8000000f3a07b6a00000047a819c540000009d6865cb0000d7907a170fc000000bf665220000000221c9074800000081e03f0000000030fc84c900000007e320f79⟩,
  ⟨10000299649,104480,15,0x7ea3967d00000042c863a54000000aee78b520000002ed95db0c00000168f1681c000000bbdb54e8800000080e152190000002249d3fa0000000db2eddf50000002459b2dfc000000c5e08de90000003a7aa362000000a8be66f2e000000b72b0f1fc000000c3e8233e⟩,
  ⟨10000429009,104480,32,0x351a604b80000011d337f830000004a7bde8e00000010bb36422000000204857ae000000099a55a5e0000002ae855dc0000000c2275753000000e25ad4c480003ea1127423600000093eb428b000000156ad026400000053393c83c000000dbe4eaed0000008b4937a6800000c9564cfcb0000005b7cacf24000000a12eaa82000000a2cc2935000000118609afe000000384826bb0000001c4e66f0d000000858999d8000000084ea63aa0000003aa9145a000000152f046c400000053fa90450000000a2a431ba000000545c07dd000040881a41cc30000003f6807180000000a2301530⟩,
  ⟨10000459039,104480,18,0x3a28e5618000002272d84f700000051e86085800000c9e313ce600000049ab4dbfc000000c2211c3600000027094127c000001046eec5f0000006419331b40000007e20b7ad00000034eb2cfec00000084f08d73000000369a213a400000087ec61f60000002859183200000007e26599f000000293b88a00000000aa200b1f⟩,
  ⟨10000068649,104481,32,0xbf9b5f1d4000000926f7730000000a9bb5b5a8000001556d51700000005249d1e1c00000138e542bd000000ac8acbea800000128732d6b000000461cc81ac0000016f731217000000281b42b0800000120a3013e0000002b29bc03c000000bce4e4e400000090f8b834c000000f1a6d8e8000000428833c000000016f6cc85a00000022192c018000000cfeca6b200000045fa256800000013fa294f6000000ecaa22ae4000000fc26882000000089c8213d8000000c5647fd10000009c0915a84000001be6640a50000003ab88ecbc000000e3e625be00000044dc08cec0000007ea42140⟩,
  ⟨10000128709,104481,36,0x42fae534c00000156b17fb900000022a8db844000000b7e16b28000000267957414000000b9635273000000608a54808000000a161158400000095a8c502400000c06f113f70000002318445bc0000023a3110930000002aec3ec68000000df64f93c0000008439b84900000015028da2c000000777ab55a80000023022c3e600000022e9b0c44000bc1b1b2ad8600000032aaab1100000015da8a7e2000000378aa705c0000008d28653e0000003b99175d800000241aa51a500000143aa10d20000000d9b03ca500000067db8b6a0000000f86016200000004f1a04104000000edaa0e12000000260c022e400000099a8088900000023190122c00000231ae0349⟩,
  ⟨10000158739,104480,23,0x22e4a678be2000000482962258000000cfe3832f00000181bcd495000000138e73ce500000037e8cab40000000d3b327a80000005739c3d98000000f7730ddc0000004a7cc2098000000bce9080000000063b93e9600000019726f957000000332b3c46c000000c564e50b00000054fab74440000009464aa6900000024091be14000002876e6d610000003f6c10194000000f1ac2e180000001fea89724000000fc2a110c⟩,
  ⟨10000188769,104480,32,0x14da2e8e3b2400000129e58a7c000000ac7860b08000003866f81d600000020c85cd540000016aeb59a70000008398538c400000104614dbf0000003e9952118000000cf2b3847000000531ccac44000000f3a127b2000000270ac96a00000010429230f0000003da9c48bc0000014c6b08a100000044f83ed9c000301ece0f918000000452ab72ec0000010d26d84b000000258834708000000e262a763000000315aa96f800000159e69183000000bcf9a4560000001502e7a10000000356a99cd800022c9de664f1000000545c155a400000129a240d10000005fab8e374000000d9a427a4⟩,
  ⟨10000308889,104480,38,0x1ad6788623b80000011de383f90000005799ded640000050ba97ad40000002e5bd79f8000001043152c80000003209d0e70000000a5ed4276000000356acffe8000001736335ba000001dac9cb1f80000011ba52c05000000275843ce0000000b4e10e3400000050fb40e480000009aa901a00000002858c03b00000028b22f0bf0002a85d0bba1000000009462e7770000003a89b73b80000010d2ad68400000062d9b00800000009266bc6c00000081cb2e4cc00000472a0ab1900000058d8aabc0000000a4e8900a0000001feba06fc000000c22a708a00000040a999cbc000000be6866d7000195164896730000000c2e658710000005a8c122c00000014de8479300000021fc109c400000130a21f0e⟩,
  ⟨10000338919,104480,38,0x369ce58d8000000d42d7dfc0000003a7b5dc3c0000014ded543300000038fa52448000000baad44d8000000812a4fe5400000438e533e000000047cbcaae8000000a2a128dd0000003f68476ec0000015dab0c4900000022ac4029400000192b0fece000000710b3d7c800067bb666eaf60000ccd47bb95b00000019228dd72000000b1c834084000000d0a6cf3d0000002409b1d3c000000a222a55f00000040a8a8fb80000015e268749000000842a1cccc000001a020654c000000672997f8800000159e059cd0000009f9b15a480000007eaa463a000000a82890d40000000c2ee2b430000003b08094fc00000107e619dc000000342b865e8000000caa612a0000000518883dac0000009d600adb⟩
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem checked1_432 : CheckedRows 100000000000 510510 10000000000 63338216280 xs1 rows1_432 :=
  checkedRows_sound (w := 104481) xpos1 rule1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def rows1_456 : List Row := [
  ⟨10000461349,104480,15,0x34915a1943c0000002079e3c90000000bf658d8f00000030f951050000001c2e136e600000042fbc6af40000012aa8d89e0000004c7833c0400000159eea50400000065ca9f6c40005b067227d8a0000004a7a1aaf00000016ae054a4000000326b1340c000001c5e80873⟩,
  ⟨10000010899,104481,26,0x4ecb5c7580000010e296de1000000d7d953490000000b4f14cc70000002709cf198000000ea33352300000037bbcb3d8000007246714230000004078c0930000000c226fa7e00004db659bc8b40000008c64e08e000276893bb6588000001f5a690e000000129381e774000000c8206ff800000040ab124c80000013fa4460a0001b062da8f85c0000008d20386000000025480966c00000150a219020000001fe804984000016ae6811b70000008c090355000000084a608d9⟩,
  ⟨10000040929,104481,25,0xde3397c50000004d6865e2c000000a171583f000000671955a64000000c8e94fa20000003c694d4840000015b3125c40000005549c6fb800000099e8deef0000002c9a3612c000002446ed3c300000034e9b1d5400000085a0a6c80000002c99a9364000001786e95a40000003668242c0000000e6ea80c900000062fc9e7a000000155206ff5000000893a1845000000087e85b07000000251815438000000b9603f65000016403805e74000000df620a2d⟩,
  ⟨10000070959,104481,30,0x21f8e449c0000010ba57e8800000049285df94000003c02157e600000037dbd4500000000c8eb236400000030384660c0000031727165200000214e83bd0800000085a4e99600000028bb38a3c00000f4b2adbe90000008d2c3470000000097a8c5b4000000e16a2fcc0000000d062b4d80000004f5828f18000000c9269b2a00000025ec25474000000946094550000004138a49500000014264801c0000001fea1b49c0000008aae6a7000000053799a9740000013ea2637900000072c8117f40000024a6a150e00000107680404c00000080e20e39⟩,
  ⟨10000191079,104480,30,0x5a88e0fac000000a225657d000003a1cc57604000001462140e600000027e8cb5a8000000d3a12240000000885a45a6c0000014ea30a21000000465a41afc000000b7e90308000002838abe414000000dbeef7cf0000008398b7740000002776adc250000009b3cb4c20000000b664cb300000002ccab22340000007f6eb48c0000003da8ac888000000c830b1f40000018ea922dc40000015ca089170000016d4a221b4000000c5e884e800000035d81c9b0000001b460685d00000037bb96b24000002fe664efc00000042f812584000000892644bc⟩,
  ⟨10000221109,104480,30,0x329b65a4000000430b38d510002208a8ae1b40000000fa6965dd0000fea6ba5157800000153ef419f000005da5acfd8800000092631d1700000038f847084000006cb20f7640000004a693bd380000008c60ec6f0000001f89bb00800000261b0d6c500000024ea333cc000000b960c23f00000084ebafbfc000001efe6b9b90000005768a1414000032d76084e8000000792c9ecf0000000a1685d79000853ca181674800001257e04886000000510a0fc2c00000207a21a150000003069057cc000000ec2214c20000014eac84f88000000dbe20757⟩,
  ⟨10000311199,104480,25,0x84e793ec00000053f8e11fc000001046b79fc00000035d85a5e00000008c67659600000099b856e08000006b0295b7d000000c6385268400000104eb3237000005b8e847ad4000000ba2516a2000000356940a9c000000dee4e867000000aa181c0f000000093a25e170000002b2a0f678000000ec203d740000004f598c358000000e4e42fb90001f80c3c8ac400000051b72282c0000068ab809af40000011c2820e6000104ba080790c0004c43fec0e1e⟩,
  ⟨10000341229,104480,31,0x1636994970000003cf964b940000015e2f8b08000000251bddcc80000008fe15eee0000008e1a553a000000080f142d100000020394ff58000000eae73ccc000000323bc9e0400000155690f6800000033f93fc9400000097a4de880000003dda379ac000001b0e0dcd400000024eb31768000000d3aa966c00000035c82368c000000b1e276ee00000021f99d4d80000035aa86a510000005339193f80000009fe6615400000076a99357c0005934da43d2f00000042f98f2f0000000fb623a94000000efa88dba40003749eae31ad000000245c8b584000006123011ec⟩,
  ⟨10000403599,104480,26,0x567be23b400000102ad878000000051ebdf9800000008fe16cb90001e2e9abd9a38000001346b66270000005a894c68c00000152e531410000005e1949f3c000000ca62fe3200000c453a3f114000000d424ec3600000058daac91c0000008aa4abd4000000594c247fc00000143ee7e2d00000028481690000000087f250b500000030b992f64000000c932379e000000362b0de18000002ffe42c3e0000006dec8adb00000022c6c22fc00000069ec82a7400000096260877⟩,
  ⟨10000433629,104480,34,0x4569e5b7400000564e594ee0000004078dfc4c000000d7277b38000000b0ca5a0440000016de167970000002049562bc00000081334e8100000139b9489a4000000d4611e840000002ae845330000000a162fa420000004208bdedc0000013b30f74f00000028593cb90000000b02ced2a00000058a8b1b8000026d73609fb70000003159238dc0000012868866200000027f920b90000000eaae814a000000356c1a59c000000ec2c673c000000d82a91b180000016ae6468b0000002f388fcec000000fda83a010000003c6b0caf4000000b3e03064000000303a88bf80000016a221b6e0000003aac051a400000159ee065c⟩,
  ⟨10000463659,104480,31,0x2f3617f270002d2660cdf85c000000deeb72e8000000fce94cb5800000080e50c9c0000004528c2400000000e121084d0000001fac40cd000000098e0f9930000006c583a218000000b9e0e858000000284938ce000000093a0e2ac0000002d99361f8000001b9b0c4500000004a4a2fee4000000d0acbfa10000af27582a66c000000962a9acc0000005769a40d40000012b208ef60000001fd8a36c4000000a4e0750e00000030691bc7c00000093a668080000008e1a98f58000001136846ce00000096880d74c0003530aa21cd40000005769834640000012862083e⟩,
  ⟨10000073269,104481,28,0x48ea5f00c00048570e178d5000000d1fb5a9380000008fe1661d0000002d5857fe40000009fa35eea0000002df9577f40000009d65427e00000027e9c1158000000902afef60000004ac83fa580000016de0fe00000000bfa92f6dc000000c1a6b1eb00000051092bfa4000000dfa4aaa60000008b4aa871800000089289acf0000001fe82563c000000d8ae8f1e00000092f89fc34000000fda47c8f000000cda81b580000001af246ac7000000419b998e400000117aa50c7000000e84c937f8000002b82a3651⟩,
  ⟨10000103299,104481,22,0x2b10e88e2be80000015da56c9f0000002e89db0b000000887e34970000000d9ba52108000000eae5369600000042e849f040000008325211800000055493ab84000754be26d3d500000054c83421c0000147cb0ce17000000402bb34d0000000e9e2c7b50000004a48308f4000000aca0b37200000033fc26168000000b1e08c5500000085db9d6c40000017f6c48c300000053788fb60000000f9e005e0⟩,
  ⟨10000193389,104480,29,0x1606b91a600021b1e7ce2514000000903182cf00000031e8dff38000000a06378870000029fdb5948c000055e4ab5f9800000070eb55e5c000000c927559d00000056ca513f4000000c2e5262e0000004388c3b640000009aa6fd7c000000555cbceec0000008360f1fa000000258a39b5c000000a172e2d700000034ebb6880000000f160d955000000be5ab45680000014f64a57c000000434c26884000001046a74fc0000cf3b381a6b00000018c2465c70000001fd90d1fc000006b1b22e0800000072bb08710000000bf662078⟩,
  ⟨10000223419,104480,30,0x419863e24000000812984fb0000004a18de8ac000506c36163740000179ae9d3e28000000b961467d0000004d6a515e4000002f1b1413d00000052b84f29c000000c22d268e00000041194605c0000011b6f12af000000cf692d6200000011f24aa2000000054c8aa39c0000019f6ea7a6000000c6c9a603c000001106c90bf0000002ed99d018000000b3e0644e0000002249152b800000165ae4cc7000000329892598000000f1a842dc00000036ca8d3d0000000e4f22119000001b26906684000000c8f0156f0000002d5802ce800000157a806e7⟩,
  ⟨10000343539,104480,29,0xca67880d00000085185fcc4000000df6b57bd00000025e9535980000007f613ba800000041384df2c00000093af334a000000acdac84980000015023200c00000031e8427e00000011d2506a90000001fa93f2d8000000b4e6ee280000002c0bb6a500000019072d34d0000004d4ab4678000000b02ac9e6000000c1abb10a800020918e6c0e4000000245caf470000000c560aa70000000576929d40000000cf266d1b0000004fa891694000000d07232fd000000303a89310000000dbe21a3e000000518b020a000000147a60598⟩,
  ⟨10000465969,104480,29,0xb9218ef9000000452ae0a280000011ba17d910000003a7a59220000001042957c4000000263a55048000000bb694a0500000030f9cf7ac00000119673bff00000036c94df300000011969164d0000029c1c424f0000000da6506b70000004199419f80000027869022e0000002eab3ba180000013c6ed921000000234c33db4000000952eb7830000002d582d43c000000836669a20000007a6c99764000000a2f0536c000000d10b936740000008bb036760000008fac8d588000000892e2b2d00000037e805538000000c9280260⟩,
  ⟨10000495999,104480,29,0x14c2187150001831c585dac8000000a1716788000000648cd2d7c000001c5e94af30000002c0ad1480000000c3ed3da90000006c294f580000000b97137ed00000234584d6ec000000b2691fa500000030bb434840000016ca906550000003fb83a55000000243e2e24c0000002278326600000015822b1e00000002df9a5508000001da2c81ad000000411a1d588000007ceec70930000004f199ad7800000113665e900000ea66fa12fe40000007e242b2400000087988892c00000238a607960000036bfb812580000009aa00115⟩,
  ⟨10000075579,104481,19,0xb3f932f928d0000007a7bdc52c0000017721711a000015746957ad000076d84e748ba0000003a7844e5c000000d8b2fdf4000000465a322e00000014ce08c4a00000051881da30000002f96c5e76000000968b94ac800000100ac48ce0000006feb106cc0000008d2640540000003fb90d830000008bb32279d00014a5bd8848580005e362280192⟩,
  ⟨10000105609,104481,28,0x8f38e0dc80000011ba16f7e0000002f9a563800000014fe357180000002d985386000000092611bbc0000003e48c51a8000bb53524fc4900000033f83e2a80000011860e5f7000001148ab87ec0002f38722dc7c000000231935e5400000081ecbba40000002a89ac3d00000009facac2c000000857b2aae0000007736893320000002e59a2450000000eda47b2f0000005bd81d7e00000020d2463240000005dbc1881c00000165a04810000000461a0b89800171690e227f5000000b7cb07fa4000001a7e406dc⟩,
  ⟨10000225729,104480,25,0x233638d8c0000002949e26e00000010d2583d500000039b95e8e4000000a22d4efb0000004c7a4fd08000000da6f2cbd0000005a8943ffc000000fd610ab2000000495ac01380000014ff2f8410000003bc8ab494000003baf29a5e0000002abba5148000001286c94180000003aa823bc0000000c56689370000004bb81d9c4000000f1b05d1b000000326b9160400001335ae438100000032d98f8240000013b242dc100000042f889314000000892c0957⟩,
  ⟨10000285789,104480,24,0x2a8963898000000c8f1786e0000004e3a5e144000000b3ef75350000005dc850090000000caab176c00000035c8bda68000000fb6af165000002f09b3c12c00000135b0eb28000000492ab639c000000f1a6b3e700000020c92ccf0000007a3607fcb000000edbc9e7f4000001473063850000004cdb955400000013ee453e90000004fba0fcc00002caf3263ae70000004f1a0dc2800000089ee2c2b00000053d8881e8000005f4b00e37⟩,
  ⟨10000315819,104480,23,0x80e1922700000078386417c00000135ab82e50000002c98dc1cc0000008929265b000002603bc8720001cabe62116f6000000332a44ad800000152650c42000000297bc0bd40000021470ff660000003c583e39c000001f664df9800000027fb34450000000f6a2cfe10000005b7c2d7300000180260a9830000002218a9654000000c9a08e2d000000293816824000000bce24a950000eaf8d905d7c000000c4700267⟩,
  ⟨10000345849,104480,22,0x20d965358000007b9eb8fa30000005918e310000001526e3833600055c0dfbdfb740000008c6558dc0000006909cdd4c0000016a271d410000003a284554c0000027866c3610000001fe92de600000013366ab9800000501cc28460000000b9e687a4000000221a21550000001a0267e8100000047081722c000000e6ea49ad0000004f1a90360000000f9a83d51000001976c8a4240000010428216f⟩
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem checked1_456 : CheckedRows 100000000000 510510 10000000000 63338216280 xs1 rows1_456 :=
  checkedRows_sound (w := 104481) xpos1 rule1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def rows1_480 : List Row := [
  ⟨10000447069,104480,32,0x378863ba4000000a4e584e500000051085f3a4000000a0717557000000297adb110000002f4a5453f000000540bcc71c0000007f672ea900000020c8c2e04000000aca909c50000004fbb418d800000115ab06100001a3bd093ed30000000fa60e8d90000003a8bb9ffc000002acaadad20000001fdbb6568000004d662ba220000002cf8a5a080000009aa68f780000001fd92357c000001d6e671950000002609974380000027f2a56880000005e5b917bc000000836641340000011f1b0d77c00000126a63062000000986b8b60000000113e8164100000059f9029d8000000aae404d3⟩,
  ⟨10000507129,104480,28,0x1fe8e022400185283237085000002021a5bed8000001b7a16c4b0000008c6a57140000003902b56e10000002248d2294000000926116410000004e3c450a8000000b262d02d000000212a2e8f400000150a6a0fd00000046daa6f200000034f6c92c20000005409a065c00041dae307fbd0000006ea91e888000000b26473d8000000fc2a9cca00000010d2265ae00000020dc9794c00000214a04a840000003bc88ebfc000001772a177c000000d58c833fc000000c5f20bd80000008d0881c000000011c20044c⟩,
  ⟨10000026649,104481,22,0x20c8e5774000001256134cc0000001fa84c6d000000091672abb000000389944ef0000001d6e90d8a0000004c28bbe700000007eacd5340000002278b2d540000050ba4b44700000032ab2a5280000013d669e580000002549242480000014c727d6500000031781ed940000011dea650e00000028b8193500000007e204f8a0000002b2912af4000000b1e427e60001f4687886d4c00000124a4007a⟩,
  ⟨10000056679,104481,22,0x6a7be3bc0000000a225706200000047acdb9b400000097a3570e0000009c0b4ac50000000c2eef97c000001112cbb194000000aee4dd0500000039ba340780000027226c1340000009299ad754000002b370a9910000002d38a77e000000163647e810000003ed99d5cc0000010ba675590000004a7c9d1a8000000926670830000006c08146b0000672b8a048260000003dac014e8000000cfe601b4⟩,
  ⟨10000176799,104480,33,0xaca58d75000000285c610740003abbde74fc000000035d8cdff4000001b9a3197300000039b8454e0000000c3e7109700000072c8c2a440009b3c0e5019600000058ac3f72c00000259a6e46300000022493365c00061d3ea2c31800000041f92d3380000031830b07000000044daabb54000000b2a2a7610000003e1ca957c00000179e09f3500000032a825b540006077ae0924b0000005098a15a8000000832681d200000021381d4dc000000be666bb300000054f8960c0000000fc205195000000ba0b139bc000000dfa04a930000004f5b9118000000089e231be0000002dfb8b3800000016de61085⟩,
  ⟨10000206829,104480,25,0xb3259489000000bbbae40c40000047e698fd20000003f6b6365000000228b1882d0000005ae860564000000aba774eb000000260adba38000003bae159330000004a7854e8400000162a74c490001b476cb5121c0000014aef39e2000000581bc2b10000000eae8f61d000005678cb2c7c0000012562b643000000356aa0ce80000008d24726d00000059499aa400000011b64681b000000203a978c00000015522527b0000002e5804054004ed4a9240153⟩,
  ⟨10000296919,104480,33,0x88618f6c000000402be32680000009c2586c70000002079df48800000085a3765600000032d85bb6c0000010b236ace00000021fad46980000011863513500000023f9cd9f00000008c671f9d0000039389478f8000000a2ab0c120000001fa8befa4000004b2e8fbbb00000028193dd00000000a160e39300000027ea30b580000008fe6c196000000315a282ec00000084e49f900000003c69a6490000001b7a682cc0000004fe89a688000000aba661d00000007b5b9734c000007b3ae55c60000005eec1125c000000d72a3ebe000000cbcb8ccac00000097a4323900000020490b0c000055ebc680d03⟩,
  ⟨10000326949,104480,24,0x879b64f8c00000089e783ee0000004fe9dfecc00000165217d7a0000003f09de590000005fda77903000001575a5907400000095234b8300000053094d76000000087e5335c000155967bc93ac00000120a50cba00000087ecc27f80000013524e0dd000000fbabb4848000000f1a6c3560000005379a67400000035c627c8e00012f152c17dfc0000009c2055c600016eb31b95230000000d06a38780000002d5c0a744000009ec640e81⟩,
  ⟨10000486339,104480,28,0x3c58e32900000012e2380d500000022eb5e2e00000012d6572f500000065ac586100000010e2957c6000000207855d00000000b32351430002d2439c4f954000001bfb135390000002889cb73400000115a1007a00000046da3ffd0000000d8b0de39000000495930944000001646eb56000000044d9aa00c0000011d2c953f00000059faa281c00000094726e7c0000002c7a98cb0000000c924582a000000545893564000001646041d700000037d98cf8c0000008aa0306800000024ea89b380000022b241a78⟩,
  ⟨10000035889,104481,31,0x14c2f8fd00000003da857eb00000009c215f0c0000002b2bcfadc000000e9e73b3900002982e84b00800000104691f220000002408c5a88000a1e2a630ece0000005cdc40470000001f5a2fee70000004fbb3e96c00000084a2f67600000050f9bbbc80004748ae6e4fc000000324ab612c000001a9e0d1cc0000003bc8334dc000000a164cb330000007da9b20e40000018622b0360000002caa24b5c000000cfea8d7a0000007ecba0e5400000150286a73000000356c11074000000a3683a000000002e7a8b9e8000000c9221c9900000051e805608000000f6a2107a⟩,
  ⟨10000065919,104481,27,0xca678f2d000000332ae2fa0000000b021851d00000134fae0b90000000a3717b490000002408de084000000f1a36e9700000035c84e5f400090ac8af2e1b0000002849423cc000001cba6f2ad0000002859b8e5c0000014f62e0fa0000004a1a37324000002d6a0d4ec0001b0c6e834dbc000005c4acc571000000792ba7160000000a0608e2900000027eb98868000001e1a85e4700000050991784c0000026cea440500000032a98d32c000000ef20312b000000713c02838000000b5a00980⟩,
  ⟨10000095949,104481,25,0x976796d81f00000002f3ad6b4800000113694bfb000000393b504e4000001e9f327140000005788c58a4000000b2a5033f0000002bb82ca2400000084eaa89d0000002d38a894400000087e2936d000000957ba3cf8000000baa68cde000000203a199f800000124a05f5b000000306895c40000000b3ee557e0000007a78150e4000001af324a850000004f1a926c8000000a2e43c1d0000003e9888e24000001c6a41cfc000000e1680710c0000020e6c031c⟩,
  ⟨10000216069,104480,35,0x9fa18e66000000323861eec0000034fa7847d0000003629dc084000000f8634a2000000097e8cfb84000000c5e53bb90000004109ced2800000093a508860000002819bfc0800000d6720fb5100024a57783d44c0000011f22f4b60000002ed9b9000000000da60e0370000002c0a3227800000085aac273000001bba92d9740000010be0a971000000461a29e5c000000a062a3080000002cf925124000001526481720000003c5a203a800000099aa7d16000000465899e1c000000e3f25db60000007f7b172400000008aa440ce000116e6180d874000000a2e22e6400012b0b1a0aed40000012be02ae6000000695a84e10000000c83205db⟩,
  ⟨10000246099,104480,36,0x434ae50b0000000962f6d810000021e7b5ab98000000aae36a000000004a785906400000171a5580d00000021fbd500800000275e5404c000005ca884b4980003c53c2d254500000024e8c707c000000b32b1b2e000007d73845eec0000021e290d4f00000045e8432a8000000b6610ac60000002ab8c122c000000c820f7d100000052483d46c000000f868f2fc0000003038ba5e0000000b262ca0600000047a9b096000022f5fa2b1610000002abaa8e70000000aca686f70000003698a0b98000c9f2ea27e3e0000001fea9ed3c000000e1267931000000267a193ec0000010d284eca0000001f8912dac000000b326382500000048288a348000001046608b2⟩,
  ⟨10000336189,104480,25,0xb6718f7300000022ecded5400000180eb62670000004b5c53888000001bff11a570000005678454fc0001de7a24f137000000231839d64000000da62cbf50000002279a8f60000000fc209f0d0000002e8a9dd1800000104e8772100000028da1855c0000008aa85cae00000027f8151680000012e244f5c000000285a911c8000001622c403e0000003c588d4dc000005eea035240000005ee80b484000000d5ae1f830000003f5c8554800040166e0095c⟩,
  ⟨10000366219,104480,27,0x2d791258b750000002f38613080000011ba3825c00000027fada05800000144216254000000605cd574c0000015daf3cf60000002949cb1d4000000902d207e0000004829c55280000012aa71135000000329838eb0000001552edfec00000027e936b600006ebeca6cd5600000037d930ac8000000df66b0b700000078b8aa9b40000011c2ea499000000267927ab80000013eb09ac4000000542a24c4c0000012872752c000000786c17f34000000fee8354c00000027e80d1c8000000eaec313f⟩,
  ⟨10000428589,104480,33,0x84ed78560000003068dd5ac00000104637385000001abecd3f280000014fe337b60000003f69c87b000000387a5167b0000003e78c441800000162270ec500000093e9c1a1c0000009622f4150000003f68ba384000002176ce72f000152d3b834aa40000009fe6c98d0000003b6ab1f44000000c1aebc9b0000004f5c28af4000000a16079ec000000284a9ab080000014428669500000058ab17018000000a4f0592b00000031780f2a4000001b92039d6000000332a8df5800000129ee31b400002352c80a080000000a36c2749000000e5bc06c080000010be616980000002e58834ec00000157a406ac⟩,
  ⟨10000458619,104480,22,0x231ce39fc000001ea6f891d00000054995d6d000000089e36276000000c7ea5238000000101e139f10000001feb49fec00000081f3115d00000045ec429c4000000d9b2f62a000000297c3c0f400083d3fa0cf0f000000213b2c60c000000a2aaaf830000002a88a6298000000aa24853c00000033c99c758000000ccae3b720000002ea88e6a4000000f6a6365200000053080bc6c00000126aa02d0⟩,
  ⟨10000488649,104480,31,0xec2d8b2d000000351be1a10000000dbf37c8c00000076dbd8024000000aca154af00000021385331c000000de252cd80000002ea9c8904000000aca6fe2e000000342a3dfa0000001516ef63e0000004bb83d66c000002faa6ed560000004c783672800000081f0c9ee00000042982db0c000000cb62b4da0000002499233000000012b2c8a10000000bff81c2980000008c6066be000001667b98b80000000a06256be00034eb34a955f0000000e3e0540d0000c40c1894aa800000129e446e500000030890d760000000a22c2c8c00000028b9037a4000000d9a60bc0⟩,
  ⟨10000098259,104481,33,0x2f1b196940000002978645d400000366f183a20000004349dfd8800000cf0b158de000000410bd37d000000090334274000000308c4fd900000014de13f4700000035d8ca1d4000000c0e524d40000003c6c48034000000b2b310ac0000002b29c3abc0000019f66f9e20000004aacb8ecc000000cf20e08c0000002519b79c400000114a8de5a0000002b28363b8000000e966baa100000064ecab444000000a2a89b92000000465ca1d5800000084e47dfd0000007a6818614000000c2244c5400021818aa9088c000000da6431b00000001fd887b740000019e3212fd0000045d790412c00000084f00491⟩,
  ⟨10000128289,104481,24,0x9c385c708000000db2165e5000000641ad93d0000000fee152a800012ab9c9c33dc000001d6290a840000002eaabe3bc0000018624d14f000000245a33654000000caa0c7af000000f50c2f9ec00000100aeafa60000002679230500000007f607c0c0000003f689cf70000000d3a26a22000000378b1a3cc0000014ce251460001632b6911ae80000016cb041c100000031780a12c000001786225d000000042e887cd000000120a41eff⟩,
  ⟨10000218379,104480,26,0x7ac8e21c0000000a0617af50000003068d63c80000015ce33b9400000033fbccf9c00039282a528350000011b5c42d8800000129a506ee000000303c41904000000eaeb0578000000bcaa3efc800004ef864e501000000510a387ac0000009fa6d7810000002079b5d6c000000c2eab9f80000009a7a26f6c00000142629acb0000005fdb2662800000080e48e3f00000032991fc2800000296ee6b9800000058a998f740000015e625eb800000041491271400090e8526297e⟩,
  ⟨10000248409,104480,30,0x8488e37500000009825891a0000002549e06dc000003c0eb4d410000002348534fc000f84e321378300000041984c938000000d72b2da00000002d5947e18000000d9b106e4000186b278beb48000000dbeaea5400013a55f8337d8000000f1accc09000000224ab23b400000117e8c329000000207a2fccc0000020d30b6720000003abc2115c000000d9a27a51000000533c9e3140000018820720900000044d99a2a40000008122624d0000002b2c16128000629d1a24aa2000000452c0f75800000094643cba000000311803aa0000006a2e4075c⟩,
  ⟨10000368529,104480,21,0xaa257e2b0000002c78dd638000000bb73754400000032a9dbff40000008aa54b8c00018915f94beb800000101e32cdf00000027f9c1f6c00000124ab00eb000000db283ffcc000000cca8fba700000022a939fa40000009fe0d62300000035da2fa7c00000cf828884800025748d81c078000001b0f26d550000006c2b187280000010a204fde00000051881025800000231a4301a⟩
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem checked1_480 : CheckedRows 100000000000 510510 10000000000 63338216280 xs1 rows1_480 :=
  checkedRows_sound (w := 104481) xpos1 rule1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def rows1_504 : List Row := [
  ⟨10000490959,104480,31,0x446217e3800000044d9cda6c00000153eb2b7e0000002c7ac622c000000f6a710fa000000251c3c01c0000032a20ed450000004a68375480000008860d80d000000bf9a3510000000120e6d1e4000000549b33c18000001ff62c1b40000002bb92bf2800000138eeae0b000000260aa8f98000001e8e88d740000004f78a0940000000bb62815a0000004f781f74c000000812277a000000049a89d004000000a5206e7600000035d819618000000a2e2513c00000039390b4300000008aa029eb0000003b0b89c3c00000215e2248400000047798833c00000088a80d3d⟩,
  ⟨10000010479,104481,32,0x3a8964258000001286b8895000000410ce0d58000000aae36e1c0000008b785a684000000962368fd0000002589d501c000000a227373a0000002a89cb0d800000110631fff000000a17ac5a5c0000011baf03e70000001fa9be1ec0000015ce0f4bb0000004cd8b7db400000167eedb2000000025e8b37440000080360c7ad000172031ab19cc0000012ee4c57c00000059f8ae8400000007ea2b1c90000003e9aa9f300000007ea2922100000022a9a439c000000f9b07d5400000049299e984000001606073990000002cf89957c000000cfea2bfa0000008acb09e600000012b22140c⟩,
  ⟨10000100569,104481,23,0x946d752e000000384b550b800000153275416000000a17aced94000001c2e92bff00000033c9478940000023cf115cd00000039baba1a4000000f76ee4170000002678b50c0000001246cbf130000005a8caf7200000013d60b98b0000004ecc2e1bc000000aee0b2760000006c6b2104c000001eb22730000000055e996e54000000aca051f80000002c788ee70000000caa0285a000000258a8545400000098261399⟩,
  ⟨10000130599,104481,35,0xbb61904d000000704961578000000d7278204000000369adf1a00000016f65654100000030f8570b4000001047351ec00000033c85370c000000892f4afa00000051cad253800000126a93e740000013bfacce1c000000d8ab259c0000004a1940bdc000000c3e6fe330006e190ebbb088000001f660e5fb0000003b0c37ed80000011962ca5c0000003b68b0060000000c9aeb6400000004d68a8014002804a9f086ed000000573b1dee0000000a5e271de000001ff8c9aeec0000012bf069c40000001fd9971500000383664557a0000005679916c000000104723d460000003ab88e3d80000018c263213000000e1388b75c0000011ea00a49⟩,
  ⟨10000250719,104480,35,0x20f2f922400000025e96441c000001dde789550000002f99e052c000001246f7b28000003af2a5ca180000023f696f4900000028495629400000138e74ac50000003dd84f64800000113e32f0a00016a5b394a6f8000000baa516750000006c6a442c4000000df6508c90000002a8bbb0440000012472ebe900000022ebb4e0c0000040a32c6bc0000002608b01700000010ba4beea0000003508ad1f0000001a7e6997f0000005429a4e1400000089e070ef00000047a991660000000f1a23f6e00000104498a814000000aae625fa00000036c9877dc000001f46a1a4c000000cd4a855e400000668e614b8000000461b03ad400000088620647⟩,
  ⟨10000310779,104480,23,0x88737df00000005409d95c8000000aca1413b0000003e193f3100000011362dedc00009820e82c82c000000d3a6af8400000037da2b504000000b3f2a330000000923c28cbc000000e96695e60000003c5c253bc000001107275b800000053d81ca9c0000064ee0522600000030691444000046d31a050d100000391da923e4000000902e350c00000069080d180000000d7201c100000a9842806a08000001347011a8⟩,
  ⟨10000340809,104480,19,0x235638d100000002518dab5000000167ef3fad0000004af94d418000efa8aa92ff2000095ff08c9e400000015ce11f0e000000369ac69d40000007f64f7d60000002f9c36da4002c675ae8d8780000004618b2eb80000010460ac8000000023f82321400000277646bf10000004fac15950000000aaee42ff000000384b90310000000db242735⟩,
  ⟨10000370839,104480,27,0x4666ae56276000000342bd6ac800000286671d0d000000393ac1aec00000099b2f2810002aee1393b1cc000000f162e5f200000073ea3828c000000d730ddda000000947bb3ee40000009826cead00000039b930ef000000084e6baad000000b078ac788000001b560add00000004d1aa555c00000097ac859600000029789e5f40000008d2270100000007d191bc400000010ba469500000002e4a978800000010bf05524000000320993eac00000329224ae80000003e9c8711000000100a814a5⟩,
  ⟨10000403179,104480,22,0x3e1c6475c00000120a78a180000003cea5a8b40000013d673c16000002501c4b350000000bb711d220000002e7cc36d80000017861047900000028aa3d53000001359e6f0ef0000006d583467c000000aae8cf94000000326c308ec000000aba2b8700000004839a4b74000000e8a88ea60000002168a00b0000000cfea61710000003e1a904580003c4e820379700001ba98889fd4000000b5a41aa5⟩,
  ⟨10000493269,104480,32,0x2e8c62a54000000a4e187a00000002bba5f8900000007e31715a0000003158d8ff0000000d76759ad000000576955b84000007336d528b0000009a784b95c00000143ef2cf70000003b9945bfc000002b2e911810000002e7b3e3e8000015c932ce36000000524aacdb00000008360a0e6000000420ba3b5c000000fee88c27000001071c9ff7c0000060fa06d9d0000002ae8999a400000cb72465cd0000010ee816c8c000000ccaa551e000000323a9432c0000008c604b73000000407a9055c00000159f23a9a0000005b280b8c8000004163229b3000000960804900000000be6004dc⟩,
  ⟨10000012789,104481,30,0x2128e5ca40000008c61878e00000020785c7c0000000832d6f3b00013ccda8d3860000000a12f4a2d0000005738cc154000001ce232ed100000079284b2400004cb2865240200000103e9c8d5c000001622116d10000004aa8be4a40005eda524f8de0000016b293cf8c00000117f2dbed000000743832a300000008fe4b249000000303c293ac000001b1aa9c1900000023fc258300009f5986289d6000000284b1fb68000000b9207a67000000fcb99cb64000275996c57890000002f9a8777c0000016470186e0000002d3b04ea800000150ac0377⟩,
  ⟨10000132909,104480,28,0x2129dff2c0000029c65684500000030f95649000000474e14d1a000000389bc90480000016a25152400000075b944400000007ffa30fc600000020c9c3be800000354e70a640000009a7c3edb0000000b2acf916000000434836efc0000013c6ec5e3000000213ab12bc000003902cb02a00000094ba1f2d40000013b227917000000207a9a81800000099e256190000002228154c0000001cea447a90000006c2a107cc00000210a438f900000027ea8be7800000097ac2b7f000000411c08f30000000c220237d⟩,
  ⟨10000192969,104480,30,0x852b64f2c00000214ab761400000037db5afa8000000dfb36bb800012d1f3cd5970000002c6614027000000332a48f6000000108231847000007d8b9c19ec000000f9a4ec81000000266a39c1000000099e0e181000000254934ab4000000c928c74d0000004afb2f8f000000081e8b9ac0000003848269c0000000a36a98ae0000001fec2434c000001bcb2863b0000002c9a2116000000123a870ea00000031589725000000117e83a820000003fb80c44c0000012d70295e0000001fec89d600000008bae26c200000023fa089680000011c2a055f⟩,
  ⟨10000222999,104480,30,0x3249e504c000000892389c2000000fdab61454000000fa6f818e0000003b0addbb800000089e173910000002aec515d800000098e343160000002e4acf814000001977138d800000020c8c4d78000000a2230557000001cad840a340000015164ea940000003a8cb5ce4000000d426d71d0000005aec302200000009520a2d300000027f927804000001652a855300000039bb9484c0000028b324faa00000025ec93cd4000001fa2a40950000006c3b8fa00000000aae63cc3000000350a8ebfc00000093a220f00000004a7b8281c000003916606f4⟩,
  ⟨10000253029,104480,30,0x339b848e484000000150a1617f000000329ad7a1000000117ef5d5700000175bb5227c0002ee08e746cc0000003da9cf80000000440673ae20000003c6849ea400000089e7257400009c16a948898000000a4ef1aea000014b989c327800000142730b5d0000003f59c2c840000014c21062700000025eac01ec000000892eed1c000000258b3ae340000f6d66ce4ae00000081fab80f4000000abaadd0100000059692b484000001c132970700000025ea1a8340000016af26972000000474915d840000010b264f6f00000034ea11d38000001dda001df⟩,
  ⟨10000373149,104480,16,0x12cfce3bd40000009fa18d3f00000022acdd2b000000102b2dcbf0000010bea2f1e800000104e89d3c000000293a20e00000001cea07a0a0000006d5c9adfc000000f9ee652e000000893819474000000a22c5e34000000221894ce00000059fea399f0000002d3886f080000010be6131c⟩,
  ⟨10000407799,104480,25,0xb66f8ed1000003e9c8584140005ae53a155c9000000743acffe40000007ea1357f00012e97c9cb71400000168e9295c00000059f9ca148000000c5e523e90000003ed840094000000ea2ac9490000029a0bb0d94002a1243a6b6b100021de5a82b4e8000001a1ecab3c000000221c28db4000000c2f2a096000000e9c8961ec000005efaa40160000003dda8da580000016ba2178600000037ba0461c0000018b6409b80000018b3a823b00000012b260615⟩,
  ⟨10000467859,104480,34,0x492862868000003572b88fe0000004138e085c00000131216308000002ee38550e000000124a14a1700000054fb50174000000c1b1361700000037894b340000000cfeb2a610000002fdcc9e380000015e6120f80000004af9c7f74000000eae91afa00000034e8430140000023864c75f00000063bba846400000322a297590000011b18a55a80000012ee2882c00000037d9a0cec000000d47082440000005cdb9ba38000000b5a26635000000204911e84000001b47045220001a1c3e98f030000000e96e3b01000001bf8c0d830000002582627be00000020c906fa00000013120154d00000029480468000000ba3320319⟩,
  ⟨10000497889,104480,34,0x596ce5570000000c3e1878c0000004b895f51400000b3eb179fb0000007bf9dd040000003cdb153ab000002b26851ee80000011ba542a60000003fbcc9e100000013de5206200000053aac4550000000ee69099c0000003e9ac240c000000cf30f59900000172d8bb130000000bf62e3af0000004d49b4ac40000014624c76e0001d2f7f8b13f0000000f920c3b0000000620cb00cc000000aca4bdae0000006aa92d3a8000001eb64aa4d0000002e5828b6000000168ea8d8b000000588c996cc0000009c2461f40000001f8b16df000000099ec52e7000000de8c11ce400000168ea3353000000366c0995c0004cbb060263b⟩,
  ⟨10000017409,104481,21,0xc227809c0000003a284dd58000000b2a3320c00000058d9431400000028772f12e0000004079ba7d4000000dfa0e8350000005ab8b6aac000000dfa8b4520000002d39abc1c000000acacad1700000045fc29458000000a3648ca20000011f189edc00000011de863680000009aeb94120000000b02445c90000008d588e3e800001c792033200000002ca8009e00000009c26019a⟩,
  ⟨10000137529,104480,24,0x3e68de6f00000014c6b6c4d00029ea6d8d99980000011f215e6a000000530bd501c0003544c635204000000306951460000000a1732d4f00016de32cbeb14000095f62aebca00000054b8b81e0000000fee8d78d0000002cfbb40dc000000fb62ca0b0000006bca3231c00000115b0b8d50000002edaa8c5400000085aea2380000003f09a5e74000000dbe08d39000000351ba292c00000095207d2a0000003b9a083bc000000fdac170f⟩,
  ⟨10000167559,104480,36,0x4a1961000000000a12571b500000250e8570f000053d8aa1531a00000084e9d3c1000000088b34e610000001fe95141c000000a52524d40000002e58c51a0000276aba9126c000000203c42d00000000832f076c0000002c9a3c990000001352aecae0000001f89bb1cc000000a362ea0c0000001fec36a400000010d20bafb00000039b92c4a4000001186299690000013d7824118000003baea8609000000a0d89de38000000c562706c00000053181a368000002f1ac546700012354b991a6c0000008d2c39840000007f480dbf40009f873a23640000000356a0c5840000037060252c0000006fe988460000000d5a81d5a0000003a2986d78000000fd620d86⟩,
  ⟨10000257649,104480,35,0x176e598020000005b28e211c0000015e21795d0000003938dde5800000251e774400000003568d848c000000aca95d4d0000006fe852b0c0000008321491f00000048284ac8c000000fc2516e10000002858448800000013360fe210000a9e9e93ad8c000594a4e0e32c00000020d9b79d40000008d2ad7ef000006f309b25180000025be4bd24000000221924dd8000000d46884560000001fec1fe2400000882e66e5a0000001fe89ac5c0000015560581f000012dfe815130000005e52451540001cd2f791405800000083644c940000002e480d2580000009628319d00000054088a284000000b1e81fbc000000567884eb000000091600799⟩,
  ⟨10000287679,104480,35,0x64308a180c6000000324bdceec000000f16d6daf00000021f858c6c0000019071506c0000005bd84f91800000aa1a3247c000000303948504000000ba210c26000000579cc30940000060463021500000054983c2300000007e26ef3b000000baebb61d000000120a6c63200000034eaadaa000000085aeb4650000002e8aab7c0000000d9b2aa6f0000001fe827624000000a22e9ca500000027eb26e2000000160647f4800000277db1a7e8000001af326161000000203996e0c000000a160481c00000085280d6ec000000a1222c0300000042e90a6cc000001e1ae26ad00000022e806ec4000000c5f00e930000002c7a03314000000d4280487⟩
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem checked1_504 : CheckedRows 100000000000 510510 10000000000 63338216280 xs1 rows1_504 :=
  checkedRows_sound (w := 104481) xpos1 rule1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def rows1_528 : List Row := [
  ⟨10000382599,104480,28,0x275ae516c00000147b3944c0000001fa8e495400000100b387750000001fe85beec000001136161ca000000e90c550c80003601de94cee000000263ace684000000f3a713bc00000070b9c378c000000832700420000002139bec64000000b664f86d000000221ab893c000000fd66b25c000000315a2b4f4000000bce8a37000000027e8a8908000000c5e0a06106e558f33b21a0000000fa7e281770000015d2c1e6040000008fe86a4300004e8c3891e700000011d261c9500000023f805d7c00000435ea0506⟩,
  ⟨10000412629,104480,24,0x2cc95c524000000b6735e280000002979cf3200000012aa12fdf00000048384b98c000000886d2a4f000000285849430000000be67119900000022e943470000001046cdf050000009e1bb3298000000aa24af5300000156e829790000000a16aa557000000696ca5f08000003442e944e0000004af999a180000143da257840000511df893350000003cda44345000000c53b8d2e400000104f231380000003aa988744003d172c7219a8⟩,
  ⟨10000022239,104481,33,0x8d2793750000003da9de8ac0000010b33743d0000002c9b5c4380000010be169d8000000c42a55c9c000000aca145950000007febcc6f8000000e1332732000000224a491b4000000c1a4f83a00000031183aeb4000000e128cb510000005738b12b0000001d362b64900000054092c344000000fda6b08e0000004fe92633400000098f08f2c0000006208a1d84000001082a7a000000005fd899b2000000098e0663400000022eb98364000510382055ee0000003a59124dc0000027bee42610000df18890eef000000124ac313600000022780a10c0000008ba423090000002fd886108000000ca640c22⟩,
  ⟨10000082299,104481,23,0xf9a37edc000000216cdc4c800000093ad5b5a0000002e8ad562c0000048cf3542e000000b6dbd2b940000012be940e100000035c8c8f20000000a23312f40000002cc943ca800000115a10dfb0001c34948bb380000001b6eac7610000007b5aaf3b00008667b68b46400000035d9a2d7c0000010ba889d20000002f3ba230000000149203bc10000ba5fd88895800000135a0215c0000c76838882100000009c2a012f⟩,
  ⟨10000112329,104481,36,0xd43a64ad000000081e98f61000000617a637140006675e698a480000006c3be0c40000000c3e17c14000000680ad87d40000014ae1588d0000002459d573c000000f6af3b25000000221bce0ac000000bab12a8900000028aac9db0000000bb710c8f0000003dd841c240000018832fe8000000037e93d748000000c462f4a1000000393c3c1000002bc9d68e4eb00000027092da24000000c5eab45900000077caa3670000006c6ae711000000028b89936c000000bf626114000000329b96bac000000b32e533b000000249912b24000000f1604567000000369c09de8000008d3a81d7a000001f3ba8729400000088a00d760000ef078b00e24000000fee40190⟩,
  ⟨10000142359,104480,30,0x221be1988000001a42f7fef00000052b9db180000000a2e16a1c000000a4fc4ff94000000f9e33fa700000088ab4d02c0000012b2f14830000003e7a4496c0000015b210682000001ddcabf9b0000001e8e2fd3b000000315c3dc28000006146aec580000009e1938334000001e2f0dacb0000025209b19240000007fa0967d0000004aa8a539400006983608d3600000053f822c0c00000097b2645b0000005e1c97b6000000160625ebf00000076dc940c400000822ac46f2000000234c8c06c000001556a2e3d000000294a08df4000000fda012a1⟩,
  ⟨10000262479,104480,32,0x3e78e50ac000000aba37d2b0000004f195ef98000000b1e176fe000000245953a54000000d5ab44d50000003c6a4ade8000003c5ef2a790000003ddc49860000001516925fb0000001fe846c280000011b69161e000000216bbe678000000a2a6f4ad0000007139ba39800000638e4e2b900000026a8b7f48000000b2a0d6880000002d9931dec000000aa28c383000001f5c8ae2d0000000cca8b8a0000000560aa5fdc000e8c7f20972a0000004109a338c000001b9a675a40000005ccb1c4240004edfa626ea300000046e9197380000027dac34ff0000002139084bc000000edb2017d⟩,
  ⟨10000292509,104480,33,0xb3236da40000002078dae94000000a3616ae1000000281ad99cc000000b92b5662000000b12c4ad6400000094711f3100000020d8c5ca0000002bee502ff0000005bd8c06880000014deafe4c000000a469ba520000000b324d0ee0000003f09b408400000359ecc2ec00000312882d4680000009160ad2c0000003e692745c00031053e6947a000001c9ec2237c00000083627b2610fae87bfc9ea800000008130692700000021f899598000002056c62280000004fbc1420c000000b962476200000049ac1135c0000007fa63b0700000046588a8a800000214721290000000384804814000000c56e08ff⟩,
  ⟨10000414939,104480,23,0x1f769981300000059f964dc8000000b321906e0000003b98e1660000000b269828700000480bb5ebc4000010e3e16b2b0000002cc8578340000020e714ef20000003f09513f0000002afb13c900000003a294ddf40000008ba0efcc00000040acba7380000017128b7a20000003699a8ab000001208248bb20000002d391f74c000000ea3259220000002eac15ab80000007fa24d8e000000320a904ec000000ef280aa2⟩,
  ⟨10000474999,104480,28,0x3ce965a5c002a5b35b38be100000048ea5a200000000a061666d0000011e4b56bc0000000fd635ac5000000419bd69e4000000cf332c9b000000b57bc878c000009f4ab17f90000004829c481400000157a2fe430000001f8c3df80000000d5a2e3f7000000bff938e9c0000021460d6390000002f9aaa19000000147209e3d000003c95c22aa800036e78e087b30000003a5c9ece800000099aa420e0000005a898e78c00000080e2355a000000918a89cc4000000d72020870000007ad807558000000dee005b3⟩,
  ⟨10000505029,104480,34,0x10dac62528000000b4e1842100000072cc60ed0000001246780160000e194a8dbd14000000b96169fe000000288a54780000000bb69357300000058a8cb1e400000210ed205f0000005e78450fc00046956ecf203000000906bbae700005426c20e6da00000036fa395cc0000293c24e2a6000000222937a30000000c0ead9cb0002fe60dab42f00000011f24a0a50000003299a7d88000002006c9b080001eb291ba37900005abeba27b500000003eda9ba240000035fe66a7800000040789a48c00000087e2663e0000002278974d0000000b26c4910000000794b91ac8000001c96a1e6c0000003c6904590000000cf280586⟩,
  ⟨10000024549,104481,22,0x3cf860f5c000000bce56fca0000004a1ad7fec000000e9e75bab00000035d8d5edc000000cb654d040000006038d28fc00000218232bbe00000056c9419e40000014deae77f0000004af8b611c0000020428c78700000037e8a78f0000000da6099b4000000342b196e8000000c46050fb000000d5c893ccc000002a4aa4ec20000002f9a13610000001b16c450600000022490ff9c0000008ba02444⟩,
  ⟨10000144669,104480,27,0x8ba981a80000006bcadfec4000000bf637c61000000923a5d10c00000120a3657b0000002d5ad64b0000017ed734589000000213c50ca8000000d421312b00000037e8c8db00000020561037b00000537b936f380000014c28d31d0000008b7ab2330000009f0eac7f60000003f5b27acc000000bce09da4000000227a25d54000000e8a473a4000000212918a6c000000bf6a60730000003f0a15e30000000a2e6482e000000366890cbc000001e1ae302b0000004148084a0000001e4a62061⟩,
  ⟨10000174699,104480,23,0x33dab8efb0001e84479625600000013d61784b0000002ab85ca2c0000012b273ca30000002938c730c000000ee670c7f00085ee848bb5e0000001882ae8f0000000249bb5fc40000008d20c6f600000094782b2dc0000008fe07dc400000032389cedc0000008c686fac00000053381935c0000039e725bb3000000285913fa8000002acac3ea600000073580cba80000013dec25cc00000056cc85f38000000c4660ee6⟩,
  ⟨10000264789,104480,22,0x2458e2e3c000000ba2d808000000035d9de3e80000016527789c00000053f9dd71c0000014de16efb00000032495a1d4000000bf635fe200000030fcd034c0000017331121d0000004919c32240000010e23002600000045f9bed08000000db22d779000000cad835280000000ca6e89d900032c376aa1f7c0000007ea62e95000000572809e7c00000289a411fd00000024ea04620000000e9e80ab6⟩,
  ⟨10000294819,104480,30,0x4d18e4eac00000149238d930000001fdc5ecd80000015e217aa300000031eb501900000020067394b00000045284a4980000011b67144a000000315c450080000018b6d131a0000002cab42c10000000eae506b6000001428abf8c00000016ba0f1440001d0385a371ac0000011ba6d4b40000004e38324740004eeed2eab9a00015d3e5a25e68000007a328928f0000002f3b249a8000001552090d900000074a99f17400075179267a4c000000216b158bc000000de304b8a0000060a4c0b428000541ce2e27fd000000254a07fc40000015e721114⟩,
  ⟨10000387219,104480,24,0x1071addfc4000001a3e561f10000006309d4290000007e8274e900000002889d2294000000ea2f401200000026aacb754000000b3271c3000000050f9c2f940000010832fd8600000042f93f44c0000011f20faad00000046ebb60cc0000011c2ed1aa00000042ca31f2c0000020432af26000000303c2442c00000097ae7e2d00000028aa1eb0c0000010d2a711300000034188740400000186281625000000581a838b400000128680309⟩,
  ⟨10000417249,104480,31,0x8ba989d90000002c0960be0000000fd6950670000002608d335c000000c82d4542000000311c50b8c000000f3ed383b00000044da4b018000000b96b2a700000005cc849f98000000eda1132a00000081f9bffcc0000012eeaec60000000234bb7a94000004d1f0d6aa0000009608326200000024f2ec53b000000545aad678000000962ab463000000320cac85400000084a8afcf00000025492ab4400000238668bb80000003e781e6d400000114aa664e0000001f8b960dc000000902a581f00000056ca95f3800000d7b6022330000003ddb820d000000080f2078f⟩,
  ⟨10000026859,104481,32,0x3e9963be4000000b5af89670000013b9cdceec000001046372b90000003a2bdb7c00000010be3663a0000003f6bd89e40000018e6d583a00000051094dd14000000a36130b60000004138c6e900000015261158a0000002e88beeb000070edeb0d6070000009478328180000011068adb70000002d992a870000000f3ea9de90000002cf826534000000ee6092550002a13948a123800000152e2834f0000001f8a1f22400000097a671410000005bdb94608000000b4e049850000003ce9123ac0000010bae31470000019bfc06dd40000031662170d000000222a017780006a3bca002a6⟩,
  ⟨10000056889,104481,25,0x454d96184f600000024e9e085800000744ed3ec800000045284b648000001196b18bd000000213bc4ec40004047a630d4400000022acc07f8000000fee2e6af00000027e8b41c4000000db2ac21500000054cb2fa2000000087e0be270000006e98ae848000001f66eb88500000022e8a55c80000023df28895000000366b1e3780000012460706000000049291aa30000000902e397b0000009c0c0d268000000bb6024fb000000356b8447400000149280e69⟩,
  ⟨10000146979,104480,25,0xd76d96210000002d9b65250000001e6218ec00000002ab862550000005feab81bd00000022195d2d40000009aa155c20000004b5cd55b8004460bb2d474900000039b846c80000000c5e116d2000000d0b9c4b0c00000080f2f78b00000025eab6be0000001e0eacf280000053dca2b8800000018166a3b60000003789240bc000000f1ae801c000000639b197540000009fac54a9000000491c14650000000a1261cf5000001773b0612000000125e0020f⟩,
  ⟨10000177009,104480,33,0x1bfab95080000006a78dfa7c0000008d217adc0000002948dd1c80000009169726000024a67a9551d0000000deef530f0000001fdc54028000001066942210000004d1b4ecc8000000caa73635000003a0ab4d314000000d5ad1f800000004b59428f000000098e6ecce000000245835a0c00000114a0b81b000000320bacf6c000002582cab06000590f798a2730000000b9e6833d0034d1020ca06b0000003b12867f50000002d691875c00000094645b560000003668163e8000000bce05871000000540a93cf800000099a4480400000030b88a14400000b1822263d00000035c9044c400000210e41039⟩,
  ⟨10000297129,104480,29,0x16221934200000047c95f9c800000683214b960000004afa529ac000000ccab49eb0000006719d22f4000002aca526160000003ddb48c08000000886116cb000000573843e30000000c0e50b720000009e193cdf4000000a126f19e0000009ff8bc21c0003fc8f60e4fc0000f7f2293595c000720d0a6d153000000369ab36b40000014924c6e3000000378c2753000000093a48e040000002df99e048000000da66664e0000001fd915104000a5df220540b000000407891c78000000aca026d700000044f8863400000008ff2029d⟩,
  ⟨10000357189,104480,29,0x81ed8f34000000284c62ff000000153318aa4000000245854068000000eae141f2000000d58aca7c4000000c9211e0100020838ccc29e4000001e9a10a1c0000003bc8bfba00000008932ee0000000044fabb450000001b460e5ea00000097e9b8ee4000000be64dc2c0000004389ae5680000014de0a00e00018c68a8a501c000000fd6a82f2000177945c9e4a80000045ef2712c00000022eb9c2e00000015b26655f000000ae6897760000000c47049cf000000267b0d248000000de242dc700000020d9029580000011de406d9⟩
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem checked1_528 : CheckedRows 100000000000 510510 10000000000 63338216280 xs1 rows1_528 :=
  checkedRows_sound (w := 104481) xpos1 rule1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def rows1_552 : List Row := [
  ⟨10000419559,104480,23,0x5cc15219589000000477b646140000014fe764c6000000a5bb567540000013eb3493a0000002ea8d02cc000000f9eb382000000111084bd2800000b2eb31370000001f04cba83c0000067fa8cd0a000000bcfab07ec0000010bee8e7f0000002d59a362c000000b9e08c3500008d91aa1f0f0000000baa06e35000221cf98156540000013b2053c4000000510914be8000009a36651180000002c09913400000007ea2398d⟩,
  ⟨10000449589,104480,30,0x3a2a6443000000107f17e380000004418dd24c000001e8eb6d4500000021695a65800000120ed64e400000046d858020000000892d4c890000002818d184c000000a0612e410000005098cade0000001042529170000005548442b0000000b66f0fc0000000483cb4fdc000000f3a2b8d9000000294a2c524000000e6e8af020000005339aadc800000104207e19000000204b9f71800000110686b5000000053f895398000000c9a85275000000b1988f3440009461da632b4000000224889e38000000b66c1c53000000315806654000000c7a21785⟩,
  ⟨10000029169,104481,31,0x12bed9002000000dc8b62e24000001cea38b720000003f0960518000000baab7df40000005728de8f8000000892173ef00000026abdc818000000e96961080000004fe8d14640004e9286b44740000d27c494f580000000982d31650000005c98cb8380000008c6319980000005498c0df00000027bf3013f0000003cf835f0c0000013126bddf000000306a294a0000006eba4a143000000c09a265e0000000b26868be000000518b98be800000095265f03000000341b96c800000026ba45395000000203c123480000011b644201000000393c0c090000001a7ac1528⟩,
  ⟨10000059199,104481,29,0xc23184400000005a38610d800000101e37e320000003e49de6740000013123713a00000147bccb720000002afed2d770000004c48494fc0000010d2108ad000000e79c3e32c000000fda0d0060000003419b2bac000000b566b48e00000023f92b240000001eb68a6e4000000578aa89e80000092aa297e50000002e8a97698000000bce6512000000027ea12e1c00000090284325000000411b10a30000002e66e2d95000000461c887440000049ae019490000002d6883c30000000c2200a400000004a6c8213400000168e607db⟩,
  ⟨10000179319,104480,22,0x303adbfbc0000008fe5667d00000028b952d78000000ea2146080000003e19cc4100000018be72e4e0000003ce8c62c000000246e513290000003e68c3f880000010a66eed20000001faa35c6400000084e0a86400000045fb2900c00000173209b1a00012b8b3825d0400062084e08551000000ae289f560000000d4646b3b0000007f499621c000000f9ac432900000047ca853140000009ab00698⟩,
  ⟨10000239379,104480,36,0x2d3b6145c00066ca37384410000006f385a5300000009269601e0000009f685077c000000e973369a0000002d99cd1e00000009c273461000000581a4509c000000ee6112620000005abac48b8000000c2290c9400000024e9c1e340000007fb2f88c000001332831880000000f3aaac8b000000249828104000000a22e98b9000000240c245480000009d648eb60002046579a307c000000c7ac78010000002c09197c00000010468645400000054c818ae80000018bea5c170000be2758146dc000b5308b04df2000000249b137380000008ba0440d00000092088d9fc000001b9b021fb0000009ffb85cc4000000a2a40cf9000000594882b9800000107e204d7⟩,
  ⟨10000269409,104480,28,0x13c7b485e9ec00099b6da36c070000007588d875c0000016aeb2b870000002b2948260000000a161194600000211793eb8c000000d5a4ebe600000058dc3710c0000010522c93b0000004c4a31c700000022be6b84e000002b0aaa7b440000011b6a95fa00000058a9a57d0000001eb62948c0001a394baa4b140000088b2468e900000021389a1b400063c75e465aa00000037ba9349c000001256245650000004cd80f81c000001a3e235a0000000297b86c7000000105220d8c00014961e802980000001462e07da⟩,
  ⟨10000299439,104480,26,0x27f9625d800000359e37ead0000002ab95ef6c000000962d7ada0000005a88d237400052e2e7137a5000000428a4d8a4000001106329f9000000c5ccbdd4400000130a8f4460000003e183628800000098e2b1500000c0cc98aa2800000012e20a80400000042fba969000000096249c5d000000591a26604000000b02e8d390000016e9c1d8ec000000927265330000004a4a9731c00000117ee588c00000096fb102d4000001e9b034ae000000227a0a33c00000088b22220⟩,
  ⟨10000454209,104480,24,0x222a629cc000000fd6770360000003abb532c4000000902548590000004fb84dc20000000ef2d33fa0000a89818c95c8000002f1a31ea50000007bfb465cc0003f024a0e58b0000004979b5838000000b272d43f0000019ad9ad46c000001e8e2ae6c000001ee7aa640c000000836681be0000001f8b9fbe00000013b247bb5000000495999574000000b26a464b0000004d6b0f998000000b962246a000000275885bd40000019caa15ae⟩,
  ⟨10000003759,104481,22,0x1c34228e5c70000000fd6166c3000207494858fbc0000033b6b5c7a0000002df8c5494000000be6b10bc00000030bb42d68000000fa62e45900000020cc37790000000ba30ddc900000021fbaee400000010b28b60b000001118a252540000095aae8fcb000000263923ea80000010bee8d7a00000101999b9480000013ea2551e00000020c80e0b800036c796405ef000002f06c00f680000013dec0278⟩,
  ⟨10000033789,104481,32,0x393863514000000d425701f0000003bcc5bb9800000159e358a000000036fcd2c3400000255e73c990000002e884d870000000a12b19a30000006e9cbed9c000000c8e8f9980000009d7ab94f80000015b22dfde0000001fe9b1fe4000000fc20a53b000000441927de80000009528936a00000222cca3c240005eab0628ee5000000491c9e82c000000d8a067f0000000216a1921c0000009d685e0e0000003aa815eb40000010b3050090000005a881123c000000a2ae380d000000ecfc09e7000000093a21a09000000ee28829a8000004832208710000003e7c01f940000008fe40715⟩,
  ⟨10000063819,104481,35,0x89ed8887000000260a5e6480000015831769e00000023f9dd358000000ee6f633f0000004e3b570a0000000b32f54e00000003238d51b0000001d6254d0b0000002249530e00000014c71475c00000062f94ea400000069fe522ef0000004978c7904000000a06f0ad6000000639c4243401ce68762704cb00000064abbc8b400000117f0eca500000039bc38b84000000d3a2db0900000067d83244c0000031d68ab7b00000078692633c000001fa70965000000027fa1ffc4000034dde262e5000001785a9690000000255ee3d310000005b290cb0c0000027b222b1c0000007d190a92400000089ea244600000050fa83ee4000000a1320bf1⟩,
  ⟨10000183939,104480,31,0x98eb7359000000203958078000000e4ed4a260000002fda51ce0000000836534ec00008b37484674000000125ef090600000051cac127000000088a501490000007a68bdd940000051da0f56e0000005a8bb90b00000009264de12000000ca4b31a7400000087ecbfad0000004978ad7f80000061cae9e2a000000ca2a25f88000000c8e08ea8000001617a9dcc0000000da706b59000000288a9ac1800000fac626557000000ed9c95c340000011f204c5700000058aa11af4000000d3a241c3000000222b08888000000a4ea2095000000477a07d50000003916e0268⟩,
  ⟨10000213969,104480,29,0x1a26d94630000002ccae15ac000000e6f182740000002c9c5e6a4000000c2eb758100080ef38adcf04000001492d477d0000004748d052800000093af3ee4000001340a4c0c8000000d0acf7a2000010d45a397dc0000009520e47c00000020cbb8ea4000000fc20bc670000002348a94b8000000c0eaa165000000428a23e94000001aaa889c900000037b822378042cbd56ea879200000032389d8840000007ea6750a000000438b12c78000001a42648db0000002cc812198000000916c338e00000057680ac54000000aa220a47⟩,
  ⟨10000304059,104480,27,0x7e2f974600000041086371800000135af82a400000067d95ebac000000d421786000011422d85d4000000013b2b660800001195e8578a400076471615c31000000285a48f0c000000cf2b22860000005a8a48604000000fa731b240000003a2cc59e40000013fa714c2000000203bc3a500000009c310d5f00000027083b86c00000167e0d29000008d8fc93322c00034db5a2c84100000023f8aeb4000000143f28eaf0000004e3a1884c000000b32254ec0000007ad98f884000000a1702e8b⟩,
  ⟨10000334089,104480,29,0x1e9e98fab000000216ae236c000001e8695899000000356a53ae400030fcce14c92000000776b4faf400000105273394000000329ccc4100004759e33261a00000033fb48900000002b06f1f640000002aecc40f000000084a0f3b500000022a837448000001042ad17c0000002f9832bb80000035268c0c900000050982a0040000008872a51a0000002128a92fc00000102b08d6d000000d98ca33c8000000c3ea7c05000116303a1d1ac0000010d223e3e000000320b8def400000164601c940000005a39055c8000005093014c8⟩,
  ⟨10000493479,104480,21,0x7eab912a0000003a79635700000012d63310800000026094c13000000085a12e30000000fda9c7934000000b4e112cd0000002978447f8000000c3eef1420000002078b8bac00000193a8e1790000003cfcaebcc000000c3e2a3a000000047a91c858000000c7ae6464000000254c18f24000000be684f05000000362b931540004bfb7ee422b00000055e90adcc00000089200150⟩,
  ⟨10000043029,104481,38,0x306964a94000000b7e785b90000006ff95f9fc000000a4e166c1000000929bd6c3000000167e5507b0000002228d2f84000000da654486000000311cccdac00000114a313770000cf2188c3f14000002357308a2000002d509be0a8000011eb28f225000000285cbb6f80000033460e728000000320cb130c000000a060be5800000033cbae65c000000aba2b7d200000024082ab20000006fe20a7ef0000005b7922cd8000000c0e48a9c00010b03882283800000102a488af0000004fa89f6d8000001352674a600000028881c6400008cfb5265c610000004ecc95e080000045b6c54be0000002c7a8e83c00006bd7a027750000004a18894f4000001f2ac13a20000002a89041f000000120e60b22⟩,
  ⟨10000073059,104481,33,0x8ba381700000002c7b5f8f8000000a529593d0000004f185288800000147a74950000000ac8a4f788000001556d31c100000036f9cb4e0000001646d1a4d00000048eac57940000026da3144900000c57b9c1130000001a3eceae3000000222bb893000000081ecdd3700000020c835cfc0000020722c7bf0000005318b0990000000a062c1870000003089aff280000017f64b77a001214ff18aa830000002caae9d9c0000002aeca69a80000011f22853e000000308c1b4e4000000e3ea6b1c000000284a9740c0000012aac59f50000008eb80e1b800000129e42a290000003e4b849d0000001f5a009f8⟩,
  ⟨10000103089,104481,31,0x104e76ff6000000332a5b9b00000012b2167db00000039ba59be400031cae6f57160000001fa94f59c00000196613cac00000041984af2c000000a5211c2900000042f94438c000003446d0dd50000004a193f294000000e9ece2a30000002c98b78e00000009fe0cf6900000040aab35c800000080f0a3b30000019bc927d7c0000008fe29d5b00000038f82512c0000010b205f860000008b7a176ac00000157a25bc80000002459164a40000010ba43e81000001242c0efd0000000a4e235bf000000492888eb8000004c7e616450000021f6a82d4c000006242c084c⟩,
  ⟨10000223209,104480,23,0x44e2fe597ab00000036f8e1988000002a86d73a100000042ea579880000014c3359650000004a684d71c000000c5eef6630000003b98bad240000017eaae7a10000008c6ab9bf4000001346ce36b00000081fa3037c0000017baeb6f2000003587babbb00000011de2a62200000185fba9720000000a06092b6000001107c1aef800032dc2605ac30000005a380d8b4000001352029b1000000414b0a550000000bb64133d⟩,
  ⟨10000253239,104480,31,0x165a595320000004a4ce19d800000adce56c710000003ed8d9fa800066a56e15523000000e09bd4aec00000099e747f80000009478cac40000000d46917d70000021f5a446a8000000be62ec91000001f1193957c000000b4e4e5480000005a89b8db80000013eaedfcd000000231836e00000000c0f0d0ba0000004c28abd0c0000007ea892ca000000581aa2598000000b4e27b1600000021691e69000083a542071d90002d6072b9b728000000fb625cd40000004c4a92acc000001b0a84a5000000051888c118000009b62e2f72000000393888fd40000014c222366⟩,
  ⟨10000343329,104480,28,0xcc09615b0000000ca6f7c1d0000002ca95bf68000000f6af6363000000492ad89dc00000099af42c4000000384a4f374000001b9b1197500000037d941270000003ce20f1e60001f3131837064000000e120dbb70000004aa9322400000016ae8c18e000131f0382fed00000023eb0b7b20000002938aa9b8000000f772a1fc0000002ae9a6788000000e8a48ddb000000207a1eb00000000f9a2520d000000402c87cc800000135201b7c000000cd890625c000000b4e00b23000000428902220000000e4ee02ac⟩,
  ⟨10000373359,104480,18,0x342c5c2700000035c6349df000152114b4c110000001c2e327160000006ff84909c000000f9a704050000001fdc363b800000153e2a534000003b4f8a7e1400000bf2b29a45000000d268218480000027022821100000032a99fe34000000b66a6b0f0000004c4c9881c000000d7621aae00000024980216800025fe62e07e4⟩
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem checked1_552 : CheckedRows 100000000000 510510 10000000000 63338216280 xs1 rows1_552 :=
  checkedRows_sound (w := 104481) xpos1 rule1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def all1 : List Row := rows1_0 ++ rows1_24 ++ rows1_48 ++ rows1_72 ++ rows1_96 ++ rows1_120 ++ rows1_144 ++ rows1_168 ++ rows1_192 ++ rows1_216 ++ rows1_240 ++ rows1_264 ++ rows1_288 ++ rows1_312 ++ rows1_336 ++ rows1_360 ++ rows1_384 ++ rows1_408 ++ rows1_432 ++ rows1_456 ++ rows1_480 ++ rows1_504 ++ rows1_528 ++ rows1_552
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cat1 : ∀ m, 10000000000 ≤ m → m ≤ 63338216280 → CatGap xs1 m := by
  apply catGap_width (d := 11) (by decide) (by decide) (by decide)
  apply bin_sound (M := 510510) (ps := [2, 3, 5, 7, 11, 13, 17]) (rows := all1)
    (by decide) (by decide +kernel) xpos1 (by decide +kernel) (by decide +kernel)
  exact (checkedRows_append (checkedRows_append (checkedRows_append (checkedRows_append (checkedRows_append (checkedRows_append (checkedRows_append (checkedRows_append (checkedRows_append (checkedRows_append (checkedRows_append (checkedRows_append (checkedRows_append (checkedRows_append (checkedRows_append (checkedRows_append (checkedRows_append (checkedRows_append (checkedRows_append (checkedRows_append (checkedRows_append (checkedRows_append (checkedRows_append checked1_0 checked1_24) checked1_48) checked1_72) checked1_96) checked1_120) checked1_144) checked1_168) checked1_192) checked1_216) checked1_240) checked1_264) checked1_288) checked1_312) checked1_336) checked1_360) checked1_384) checked1_408) checked1_432) checked1_456) checked1_480) checked1_504) checked1_528) checked1_552)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def xs2 : List ℕ := [1, 3, 7, 73, 433, 607, 13381, 37279, 4800307]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem xpos2 : ∀ x ∈ xs2, 0 < x := by simp [xs2]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def rs2 : List (ℕ × ℕ) := [(17,15),(19,2),(23,20),(29,2),(31,24),(37,29),(41,16),(43,35),(47,31),(53,5),(59,58),(61,17),(67,24),(71,47),(73,46),(79,8),(83,57),(89,77),(97,80),(101,49),(103,47),(107,26),(109,2),(113,4),(127,46),(131,93),(137,66),(139,116),(149,46),(151,143),(157,84),(163,133),(167,128),(173,12),(179,98),(181,147),(191,40),(193,47),(197,126),(199,178),(211,90),(223,110),(227,86),(229,133),(233,69),(239,202),(241,104),(251,198),(257,112),(263,137),(269,129),(271,85),(277,260),(281,243),(283,115),(293,234),(307,148),(311,227),(313,226),(317,179),(331,40),(337,82),(347,24),(349,240),(353,113),(359,151),(367,86),(373,320),(379,247),(383,356),(389,96),(397,260),(401,98),(409,383),(419,252),(421,315),(431,157),(433,150),(439,37),(443,410),(449,144),(457,45),(461,383),(463,406),(467,148),(479,290),(487,389),(491,404),(499,61),(503,57),(509,508),(521,424),(523,363),(541,421),(547,179),(557,58),(563,507),(569,112),(571,397),(577,111),(587,101),(593,348),(599,307),(601,30),(607,423),(613,175),(617,386),(619,255),(631,428),(641,489),(643,542),(647,408),(653,408),(659,239),(661,276),(673,256),(677,456),(683,31),(691,497),(701,366),(709,166),(719,612),(727,564),(733,478),(739,489),(743,151),(751,75),(757,433),(761,503),(769,631),(773,588),(787,311),(797,165),(809,392),(811,670),(821,459),(823,563),(827,234),(829,156),(839,487),(853,39),(857,49),(859,589),(863,503),(877,393),(881,313),(883,552),(887,492),(907,623),(911,138),(919,755),(929,323),(937,550),(941,700),(947,197),(953,227),(967,73),(971,506),(977,498),(983,679),(991,294),(997,889)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem rule2 : (rs2).all (ruleOK 10000000 30030 4800308) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def rows2_0 : List Row := [
  ⟨4810891,173,0,0⟩,
  ⟨4820131,173,0,0⟩,
  ⟨4822441,173,0,0⟩,
  ⟨4827061,173,0,0⟩,
  ⟨4801651,174,0,0⟩,
  ⟨4803961,174,0,0⟩,
  ⟨4806481,173,0,0⟩,
  ⟨4808791,173,0,0⟩,
  ⟨4813411,173,0,0⟩,
  ⟨4818031,173,0,0⟩,
  ⟨4820341,173,0,0⟩,
  ⟨4827271,173,0,0⟩,
  ⟨4806691,173,0,0⟩,
  ⟨4813621,173,0,0⟩,
  ⟨4822861,173,0,0⟩,
  ⟨4825171,173,0,0⟩,
  ⟨4829791,173,0,0⟩,
  ⟨4804381,174,0,0⟩,
  ⟨4807657,173,0,0⟩,
  ⟨4809967,173,0,0⟩,
  ⟨4816897,173,1,0x99e4008d⟩,
  ⟨4826137,173,0,0⟩,
  ⟨4828447,173,0,0⟩,
  ⟨4803037,174,0,0⟩
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem checked2_0 : CheckedRows 10000000 30030 4800308 9999999 xs2 rows2_0 :=
  checkedRows_sound (w := 174) xpos2 rule2 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def rows2_24 : List Row := [
  ⟨4812487,173,0,0⟩,
  ⟨4814797,173,0,0⟩,
  ⟨4819417,173,0,0⟩,
  ⟨4824037,173,0,0⟩,
  ⟨4826347,173,0,0⟩,
  ⟨4803247,174,0,0⟩,
  ⟨4805767,173,0,0⟩,
  ⟨4810387,173,0,0⟩,
  ⟨4812697,173,0,0⟩,
  ⟨4819627,173,0,0⟩,
  ⟨4828867,173,0,0⟩,
  ⟨4801147,174,0,0⟩,
  ⟨4804843,173,1,0x1352600a8⟩,
  ⟨4807153,173,0,0⟩,
  ⟨4811773,173,0,0⟩,
  ⟨4816393,173,0,0⟩,
  ⟨4818703,173,1,0xb1ec00a6⟩,
  ⟨4825633,173,0,0⟩,
  ⟨4809043,173,0,0⟩,
  ⟨4813663,173,0,0⟩,
  ⟨4815973,173,0,0⟩,
  ⟨4822903,173,0,0⟩,
  ⟨4802113,174,0,0⟩,
  ⟨4804423,174,0,0⟩
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem checked2_24 : CheckedRows 10000000 30030 4800308 9999999 xs2 rows2_24 :=
  checkedRows_sound (w := 174) xpos2 rule2 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def rows2_48 : List Row := [
  ⟨4809253,173,0,0⟩,
  ⟨4818493,173,0,0⟩,
  ⟨4820803,173,0,0⟩,
  ⟨4825423,173,0,0⟩,
  ⟨4830043,173,0,0⟩,
  ⟨4802323,174,0,0⟩,
  ⟨4808119,173,0,0⟩,
  ⟨4810429,173,0,0⟩,
  ⟨4815049,173,1,0x8852e0061⟩,
  ⟨4819669,173,0,0⟩,
  ⟨4821979,173,0,0⟩,
  ⟨4828909,173,0,0⟩,
  ⟨4806019,173,0,0⟩,
  ⟨4808329,173,0,0⟩,
  ⟨4815259,173,0,0⟩,
  ⟨4824499,173,0,0⟩,
  ⟨4826809,173,0,0⟩,
  ⟨4801399,174,0,0⟩,
  ⟨4810849,173,0,0⟩,
  ⟨4813159,173,0,0⟩,
  ⟨4817779,173,0,0⟩,
  ⟨4822399,173,0,0⟩,
  ⟨4824709,173,0,0⟩,
  ⟨4801609,174,0,0⟩
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem checked2_48 : CheckedRows 10000000 30030 4800308 9999999 xs2 rows2_48 :=
  checkedRows_sound (w := 174) xpos2 rule2 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def all2 : List Row := rows2_0 ++ rows2_24 ++ rows2_48
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cat2 : ∀ m, 4800308 ≤ m → m ≤ 9999999 → CatGap xs2 m := by
  apply catGap_width (d := 7) (by decide) (by decide) (by decide)
  apply bin_sound (M := 30030) (ps := [2, 3, 5, 7, 11, 13]) (rows := all2)
    (by decide) (by decide +kernel) xpos2 (by decide +kernel) (by decide +kernel)
  exact (checkedRows_append (checkedRows_append checked2_0 checked2_24) checked2_48)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def xs3 : List ℕ := [1, 3, 7, 73, 433, 607, 13381, 37279, 4800307]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem xpos3 : ∀ x ∈ xs3, 0 < x := by simp [xs3]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def rs3 : List (ℕ × ℕ) := [(17,15),(19,2),(23,20),(29,2),(31,24),(37,29),(41,16),(43,35),(47,31),(53,5),(59,58),(61,17),(67,24),(71,47),(73,46),(79,8),(83,57),(89,77),(97,80),(101,49),(103,47),(107,26),(109,2),(113,4),(127,46),(131,93),(137,66),(139,116),(149,46),(151,143),(157,84),(163,133),(167,128),(173,12),(179,98),(181,147),(191,40),(193,47),(197,126),(199,178),(211,90),(223,110),(227,86),(229,133),(233,69),(239,202),(241,104),(251,198),(257,112),(263,137),(269,129),(271,85),(277,260),(281,243),(283,115),(293,234),(307,148),(311,227),(313,226),(317,179),(331,40),(337,82),(347,24),(349,240),(353,113),(359,151),(367,86),(373,320),(379,247),(383,356),(389,96),(397,260),(401,98),(409,383),(419,252),(421,315),(431,157),(433,150),(439,37),(443,410),(449,144),(457,45),(461,383),(463,406),(467,148),(479,290),(487,389),(491,404),(499,61),(503,57),(509,508),(521,424),(523,363),(541,421),(547,179),(557,58),(563,507),(569,112),(571,397),(577,111),(587,101),(593,348),(599,307),(601,30),(607,423),(613,175),(617,386),(619,255),(631,428),(641,489),(643,542),(647,408),(653,408),(659,239),(661,276),(673,256),(677,456),(683,31),(691,497),(701,366),(709,166),(719,612),(727,564),(733,478),(739,489),(743,151),(751,75),(757,433),(761,503),(769,631),(773,588),(787,311),(797,165),(809,392),(811,670),(821,459),(823,563),(827,234),(829,156),(839,487),(853,39),(857,49),(859,589),(863,503),(877,393),(881,313),(883,552),(887,492),(907,623),(911,138),(919,755),(929,323),(937,550),(941,700),(947,197),(953,227),(967,73),(971,506),(977,498),(983,679),(991,294),(997,889)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem rule3 : (rs3).all (ruleOK 100000000 30030 10000000) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def rows3_0 : List Row := [
  ⟨10000651,2997,0,0⟩,
  ⟨10009891,2997,0,0⟩,
  ⟨10014511,2997,1,0x572f008d9⟩,
  ⟨10016821,2997,0,0⟩,
  ⟨10019131,2997,0,0⟩,
  ⟨10021441,2997,1,0x902e0594⟩,
  ⟨10000861,2997,0,0⟩,
  ⟨10003171,2997,1,0x1912007ea⟩,
  ⟨10005481,2997,1,0x886a01e9⟩,
  ⟨10007791,2997,0,0⟩,
  ⟨10017031,2997,0,0⟩,
  ⟨10026271,2997,2,0x332802668000000c5600816⟩,
  ⟨10003381,2997,2,0x27159013940000011ea200e9⟩,
  ⟨10012621,2997,2,0x221b02af8000000ea2e04c6⟩,
  ⟨10017241,2997,2,0x491c011980000009fa00100⟩,
  ⟨10019551,2997,1,0xa4e20286⟩,
  ⟨10021861,2997,3,0xa1600773000000842a804d4000001646200f3⟩,
  ⟨10024171,2997,2,0x45280248c00000436a20735⟩,
  ⟨10000147,2997,2,0x1fd9027c4000001196a060f⟩,
  ⟨10009387,2997,0,0⟩,
  ⟨10018627,2997,2,0x10f2802148000000f1a40255⟩,
  ⟨10023247,2997,2,0x203981aa80000024fa00539⟩,
  ⟨10025557,2997,0,0⟩,
  ⟨10027867,2997,0,0⟩
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem checked3_0 : CheckedRows 100000000 30030 10000000 99999999 xs3 rows3_0 :=
  checkedRows_sound (w := 2998) xpos3 rule3 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def rows3_24 : List Row := [
  ⟨10006657,2997,0,0⟩,
  ⟨10015897,2997,2,0x130551a013700000021e6a0431⟩,
  ⟨10020517,2997,1,0x102a80269⟩,
  ⟨10022827,2997,1,0xdbee0b05⟩,
  ⟨10025137,2997,0,0⟩,
  ⟨10027447,2997,0,0⟩,
  ⟨10002247,2997,1,0x14c6604c4⟩,
  ⟨10006867,2997,0,0⟩,
  ⟨10009177,2997,0,0⟩,
  ⟨10011487,2997,0,0⟩,
  ⟨10013797,2997,1,0xba1660305⟩,
  ⟨10023037,2997,2,0xb349822c800000087ea0384⟩,
  ⟨10001113,2997,0,0⟩,
  ⟨10003423,2997,1,0x7f600ae0⟩,
  ⟨10012663,2997,0,0⟩,
  ⟨10021903,2997,1,0xa06000c1⟩,
  ⟨10026523,2997,1,0xbf600a78⟩,
  ⟨10028833,2997,0,0⟩,
  ⟨10008253,2997,1,0x22fe228063c⟩,
  ⟨10012873,2997,1,0x24466003a⟩,
  ⟨10015183,2997,2,0x263882dfc00000d0baa0218⟩,
  ⟨10017493,2997,0,0⟩,
  ⟨10019803,2997,1,0x12d62018a⟩,
  ⟨10029043,2997,0,0⟩
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem checked3_24 : CheckedRows 100000000 30030 10000000 99999999 xs3 rows3_24 :=
  checkedRows_sound (w := 2998) xpos3 rule3 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def rows3_48 : List Row := [
  ⟨10001533,2997,1,0xbe640249⟩,
  ⟨10003843,2997,2,0x5728016180000014ea801bb⟩,
  ⟨10006153,2997,0,0⟩,
  ⟨10015393,2997,2,0x6f2c00898000003b6f00048⟩,
  ⟨10024633,2997,1,0xdbe2005a⟩,
  ⟨10029253,2997,2,0x4a6a82da40000019cb00af2⟩,
  ⟨10002499,2997,2,0x21280155c000000bce80368⟩,
  ⟨10004809,2997,2,0x254b8250000000143e005a8⟩,
  ⟨10007119,2997,2,0x2848027b4000000b7ec0890⟩,
  ⟨10009429,2997,4,0x738c02ce4000000fd7009f6000000342a821c8000000c4640146⟩,
  ⟨10018669,2997,0,0⟩,
  ⟨10027909,2997,1,0xdf660ad9⟩,
  ⟨10005019,2997,2,0x231b0094400000098200216⟩,
  ⟨10014259,2997,0,0⟩,
  ⟨10018879,2997,1,0xaae00b49⟩,
  ⟨10021189,2997,0,0⟩,
  ⟨10023499,2997,1,0x4f8a40698⟩,
  ⟨10025809,2997,0,0⟩,
  ⟨10000609,2997,1,0xb66009c4⟩,
  ⟨10005229,2997,1,0xeaaa0008⟩,
  ⟨10007539,2997,1,0x946406e9⟩,
  ⟨10009849,2997,0,0⟩,
  ⟨10012159,2997,1,0xeb3a80119⟩,
  ⟨10021399,2997,2,0x4a4802a4000000366260571⟩
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem checked3_48 : CheckedRows 100000000 30030 10000000 99999999 xs3 rows3_48 :=
  checkedRows_sound (w := 2998) xpos3 rule3 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def all3 : List Row := rows3_0 ++ rows3_24 ++ rows3_48
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cat3 : ∀ m, 10000000 ≤ m → m ≤ 99999999 → CatGap xs3 m := by
  apply catGap_width (d := 8) (by decide) (by decide) (by decide)
  apply bin_sound (M := 30030) (ps := [2, 3, 5, 7, 11, 13]) (rows := all3)
    (by decide) (by decide +kernel) xpos3 (by decide +kernel) (by decide +kernel)
  exact (checkedRows_append (checkedRows_append checked3_0 checked3_24) checked3_48)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def xs4 : List ℕ := [1, 3, 7, 73, 433, 607, 13381, 37279, 4800307]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem xpos4 : ∀ x ∈ xs4, 0 < x := by simp [xs4]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def rs4 : List (ℕ × ℕ) := [(19,18),(23,12),(29,24),(31,16),(37,30),(41,13),(43,40),(47,35),(53,19),(59,52),(61,1),(67,29),(71,32),(73,7),(79,33),(83,18),(89,15),(97,96),(101,92),(103,27),(107,33),(109,45),(113,80),(127,55),(131,44),(137,20),(139,15),(149,29),(151,115),(157,125),(163,27),(167,37),(173,133),(179,90),(181,179),(191,81),(193,139),(197,19),(199,69),(211,117),(223,177),(227,192),(229,156),(233,100),(239,40),(241,77),(251,115),(257,188),(263,39),(269,150),(271,5),(277,276),(281,130),(283,90),(293,31),(307,99),(311,178),(313,179),(317,197),(331,236),(337,322),(347,328),(349,281),(353,152),(359,30),(367,113),(373,326),(379,126),(383,66),(389,326),(397,62),(401,336),(409,215),(419,212),(421,390),(431,136),(433,289),(439,28),(443,415),(449,299),(457,379),(461,131),(463,269),(467,201),(479,327),(487,338),(491,457),(499,121),(503,388),(509,479),(521,454),(523,329),(541,343),(547,461),(557,200),(563,361),(569,107),(571,460),(577,312),(587,75),(593,160),(599,159),(601,426),(607,132),(613,443),(617,59),(619,15),(631,285),(641,255),(643,221),(647,24),(653,24),(659,518),(661,94),(673,213),(677,664),(683,42),(691,517),(701,104),(709,260),(719,36),(727,247),(733,718),(739,420),(743,140),(751,402),(757,70),(761,522),(769,399),(773,171),(787,759),(797,291),(809,261),(811,755),(821,27),(823,372),(827,257),(829,253),(839,78),(853,203),(857,507),(859,641),(863,588),(877,539),(881,433),(883,448),(887,342),(907,90),(911,544),(919,585),(929,19),(937,804),(941,484),(947,123),(953,630),(967,630),(971,144),(977,604),(983,676),(991,950),(997,932)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem rule4 : (rs4).all (ruleOK 1000000000 510510 100000000) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def rows4_0 : List Row := [
  ⟨100126441,1763,1,0xa426203fc⟩,
  ⟨100246561,1763,1,0xba2c0513⟩,
  ⟨100306621,1763,0,0⟩,
  ⟨100366681,1763,0,0⟩,
  ⟨100396711,1763,0,0⟩,
  ⟨100426741,1763,1,0x14de601be⟩,
  ⟨100486801,1762,3,0x16edfae066c000000362b00dc4000005246e0357⟩,
  ⟨100036351,1763,0,0⟩,
  ⟨100073311,1763,0,0⟩,
  ⟨100133371,1763,1,0x7fa804ac⟩,
  ⟨100193431,1763,1,0xb5a20543⟩,
  ⟨100283521,1763,1,0x84e002d1⟩,
  ⟨100403641,1763,1,0x527e00494⟩,
  ⟨100463701,1763,1,0xfd6e05f6⟩,
  ⟨100013251,1763,1,0xe2640366⟩,
  ⟨100043281,1763,0,0⟩,
  ⟨100082551,1763,0,0⟩,
  ⟨100112581,1763,1,0x1cb200024⟩,
  ⟨100172641,1763,1,0x147a806ce⟩,
  ⟨100232701,1763,3,0x8c87005c30000003b6801600000001f46c026e⟩,
  ⟨100322791,1763,0,0⟩,
  ⟨100442911,1763,2,0x35d800a540000020562010a⟩,
  ⟨100502971,1762,1,0xd428021f⟩,
  ⟨100052521,1763,1,0xee620316⟩
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem checked4_0 : CheckedRows 1000000000 510510 100000000 999999999 xs4 rows4_0 :=
  checkedRows_sound (w := 1763) xpos4 rule4 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def rows4_24 : List Row := [
  ⟨100114891,1763,1,0xa2a20652⟩,
  ⟨100204981,1763,2,0x31e880e5c0000020e680106⟩,
  ⟨100325101,1763,1,0xec28010d⟩,
  ⟨100385161,1763,1,0x89e20184⟩,
  ⟨100445221,1763,1,0xbb6a0474⟩,
  ⟨100475251,1763,2,0x2fda8091000000085ac0162⟩,
  ⟨100505281,1762,1,0xfd620000⟩,
  ⟨100054831,1763,3,0x9aae05bb0000002588814880000013ea000c8⟩,
  ⟨100087171,1763,0,0⟩,
  ⟨100207291,1763,1,0x222aa0278⟩,
  ⟨100267351,1763,0,0⟩,
  ⟨100327411,1763,1,0x8fe20522⟩,
  ⟨100357441,1763,3,0x4f5596c05b80000004f7c01068000020ec6600ac⟩,
  ⟨100387471,1763,4,0x254a01730000000e2620565000001a968008bc000000db260044⟩,
  ⟨100447531,1763,0,0⟩,
  ⟨100507591,1762,0,0⟩,
  ⟨100089481,1763,0,0⟩,
  ⟨100149541,1763,0,0⟩,
  ⟨100209601,1763,2,0x34ea00cdc000000d5a40203⟩,
  ⟨100239631,1763,2,0x213880a4400000089260228⟩,
  ⟨100269661,1763,3,0x892a06c10000015f9a00bb800000150a001b8⟩,
  ⟨100329721,1763,0,0⟩,
  ⟨100389781,1763,0,0⟩,
  ⟨100479871,1763,1,0x89e20345⟩
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem checked4_24 : CheckedRows 1000000000 510510 100000000 999999999 xs4 rows4_24 :=
  checkedRows_sound (w := 1763) xpos4 rule4 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def rows4_48 : List Row := [
  ⟨100098931,1763,4,0x275a01960000000b666039f00000038fa80d2800000081260002⟩,
  ⟨100128961,1763,0,0⟩,
  ⟨100158991,1763,0,0⟩,
  ⟨100219051,1763,1,0x10bec0300⟩,
  ⟨100279111,1763,1,0xa5e00113⟩,
  ⟨100369201,1763,2,0x2128815fc000007fe200231⟩,
  ⟨100489321,1762,0,0⟩,
  ⟨100038871,1763,1,0xd46a037e⟩,
  ⟨100101241,1763,2,0x554801650000000db2001de⟩,
  ⟨100161301,1763,3,0x3afaa051a00000100ea80ee00000074da200df⟩,
  ⟨100251391,1763,0,0⟩,
  ⟨100371511,1763,0,0⟩,
  ⟨100431571,1763,0,0⟩,
  ⟨100491631,1762,0,0⟩,
  ⟨100011151,1763,1,0x13fa004dc⟩,
  ⟨100041181,1763,0,0⟩,
  ⟨100133581,1763,3,0x84ea06bd0000002f38011440000014f64037b⟩,
  ⟨100253701,1763,2,0x9399818b0000001be6601b5⟩,
  ⟨100313761,1763,3,0x270ec02f9000000251800610000000a2ae0175⟩,
  ⟨100373821,1763,3,0x50724e680695000000474b0199800000089e2012c⟩,
  ⟨100403851,1763,0,0⟩,
  ⟨100433881,1763,0,0⟩,
  ⟨100493941,1762,1,0xdf6404b2⟩,
  ⟨100043491,1763,0,0⟩
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem checked4_48 : CheckedRows 1000000000 510510 100000000 999999999 xs4 rows4_48 :=
  checkedRows_sound (w := 1763) xpos4 rule4 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def rows4_72 : List Row := [
  ⟨100135891,1763,0,0⟩,
  ⟨100195951,1763,2,0x293c019d4000000e3e40318⟩,
  ⟨100256011,1763,1,0xe9620305⟩,
  ⟨100286041,1763,0,0⟩,
  ⟨100316071,1763,1,0x7fa00284⟩,
  ⟨100376131,1763,3,0x2462200a50000009ef800244000002482a0064⟩,
  ⟨100436191,1763,2,0x419b80504000000b26600b7⟩,
  ⟨100015771,1763,1,0x4cde004b2⟩,
  ⟨100082761,1763,1,0x11d2e0624⟩,
  ⟨100172851,1763,0,0⟩,
  ⟨100292971,1763,1,0x1533002f7⟩,
  ⟨100353031,1763,0,0⟩,
  ⟨100413091,1763,1,0x104220240⟩,
  ⟨100443121,1763,4,0x234a8154c00000586ae047700000024eb80180000002c1220045⟩,
  ⟨100473151,1763,2,0x3e9c015a4000001292c0073⟩,
  ⟨100022701,1763,1,0x4efe40336⟩,
  ⟨100089691,1763,1,0x9c2e03a4⟩,
  ⟨100119721,1763,1,0xfc2603bd⟩,
  ⟨100179781,1763,1,0x97a00190⟩,
  ⟨100239841,1763,1,0x59022022b⟩,
  ⟨100329931,1763,1,0x36b2800fb⟩,
  ⟨100450051,1763,1,0xa2e00225⟩,
  ⟨100510111,1762,0,0⟩,
  ⟨100059661,1763,2,0x48e8006b00000007fa2016e⟩
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem checked4_72 : CheckedRows 1000000000 510510 100000000 999999999 xs4 rows4_72 :=
  checkedRows_sound (w := 1763) xpos4 rule4 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def rows4_96 : List Row := [
  ⟨100062181,1763,2,0x45eb01418000000c22a048a⟩,
  ⟨100182301,1763,0,0⟩,
  ⟨100242361,1763,1,0x168ee01d2⟩,
  ⟨100302421,1763,1,0x77a2203cf⟩,
  ⟨100332451,1763,2,0x251880c6c00000089220112⟩,
  ⟨100362481,1763,2,0x3e69012900000008d2000b5⟩,
  ⟨100422541,1763,0,0⟩,
  ⟨100482601,1762,2,0x1fa9811a000000259a40257⟩,
  ⟨100069111,1763,1,0x117e0029d⟩,
  ⟨100129171,1763,2,0x22e9016e8000000ba2202a0⟩,
  ⟨100219261,1763,0,0⟩,
  ⟨100339381,1763,1,0xf3f0034f⟩,
  ⟨100399441,1763,1,0xd46002e7⟩,
  ⟨100459501,1763,2,0x6dbb016680000010d220153⟩,
  ⟨100489531,1762,0,0⟩,
  ⟨100009051,1763,1,0x625b001e7⟩,
  ⟨100106071,1763,0,0⟩,
  ⟨100136101,1763,0,0⟩,
  ⟨100166131,1763,1,0x1ffa2015a⟩,
  ⟨100226191,1763,1,0x1347000bf⟩,
  ⟨100286251,1763,1,0xda6a042c⟩,
  ⟨100376341,1763,0,0⟩,
  ⟨100496461,1762,0,0⟩,
  ⟨100046011,1763,0,0⟩
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem checked4_96 : CheckedRows 1000000000 510510 100000000 999999999 xs4 rows4_96 :=
  checkedRows_sound (w := 1763) xpos4 rule4 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def rows4_120 : List Row := [
  ⟨100085281,1763,4,0x461b8198400000296ee063b0000004f5b00ec000000138e0030a⟩,
  ⟨100145341,1763,1,0x8ba4061a⟩,
  ⟨100175371,1763,3,0xb9ea044300000030fa804d800000366e00068⟩,
  ⟨100205401,1763,1,0x1a5ae0473⟩,
  ⟨100265461,1763,2,0x882a81644000000be620564⟩,
  ⟨100325521,1763,2,0x6f99008e000000727aa00d4⟩,
  ⟨100415611,1763,2,0x1fa801628000000916200d4⟩,
  ⟨100025221,1763,0,0⟩,
  ⟨100087591,1763,2,0x54f80117000000123ac038d⟩,
  ⟨100147651,1763,1,0x63fec02b2⟩,
  ⟨100207711,1763,2,0x42fa017a4000000812c04b5⟩,
  ⟨100297801,1763,3,0x90280491000301fca980568000001cba80087⟩,
  ⟨100417921,1763,1,0x52ca0023f⟩,
  ⟨100477981,1763,1,0x88a806c6⟩,
  ⟨100027531,1763,0,0⟩,
  ⟨100057561,1763,0,0⟩,
  ⟨100089901,1763,0,0⟩,
  ⟨100179991,1763,1,0x1bfa406df⟩,
  ⟨100300111,1763,1,0x12920057a⟩,
  ⟨100360171,1763,1,0xd42c01b8⟩,
  ⟨100420231,1763,2,0x1fa0801ab80000013ee603c3⟩,
  ⟨100450261,1763,2,0x4ec801ad400000126a80347⟩,
  ⟨100480291,1763,1,0xba240033⟩,
  ⟨100029841,1763,0,0⟩
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem checked4_120 : CheckedRows 1000000000 510510 100000000 999999999 xs4 rows4_120 :=
  checkedRows_sound (w := 1763) xpos4 rule4 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def rows4_144 : List Row := [
  ⟨100120897,1763,2,0x3e79819a80000009d660595⟩,
  ⟨100180957,1763,0,0⟩,
  ⟨100241017,1763,1,0xe9620675⟩,
  ⟨100271047,1763,1,0x16ae60324⟩,
  ⟨100301077,1763,0,0⟩,
  ⟨100361137,1763,0,0⟩,
  ⟨100421197,1763,2,0x5db901684000000ef2403fc⟩,
  ⟨100000777,1763,1,0x13c6c03f3⟩,
  ⟨100063147,1763,3,0xf76c03b10000001fab806d4000000d9ac00f2⟩,
  ⟨100123207,1763,0,0⟩,
  ⟨100153237,1763,1,0x80ea0187⟩,
  ⟨100183267,1763,1,0x1882c018e⟩,
  ⟨100243327,1763,1,0xd3a803e1⟩,
  ⟨100303387,1763,1,0x1a7f00311⟩,
  ⟨100393477,1763,0,0⟩,
  ⟨100003087,1763,2,0x11b1a8140800000150aa002b⟩,
  ⟨100065457,1763,3,0x6e9200338000000530880b74000000b564022f⟩,
  ⟨100125517,1763,1,0x1ce24032a⟩,
  ⟨100185577,1763,0,0⟩,
  ⟨100275667,1763,0,0⟩,
  ⟨100395787,1763,1,0x7f66034d⟩,
  ⟨100455847,1763,2,0x384b004d0000000b2a8008b⟩,
  ⟨100005397,1763,1,0x234e2011e⟩,
  ⟨100035427,1763,2,0x27eb81638000942ccaa0269⟩
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem checked4_144 : CheckedRows 1000000000 510510 100000000 999999999 xs4 rows4_144 :=
  checkedRows_sound (w := 1763) xpos4 rule4 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def rows4_168 : List Row := [
  ⟨100102417,1763,1,0x89066053d⟩,
  ⟨100162477,1763,1,0x1906a049e⟩,
  ⟨100192507,1763,1,0x88aa0315⟩,
  ⟨100222537,1763,1,0x2b9ae6012c⟩,
  ⟨100282597,1763,0,0⟩,
  ⟨100342657,1763,1,0x113e20201⟩,
  ⟨100432747,1763,1,0x1516e05fe⟩,
  ⟨100042357,1763,1,0x9c28026e⟩,
  ⟨100079317,1763,2,0x39bb811cc0000011de0010d⟩,
  ⟨100199437,1763,1,0x144220460⟩,
  ⟨100259497,1763,1,0x151640332⟩,
  ⟨100319557,1763,0,0⟩,
  ⟨100349587,1763,0,0⟩,
  ⟨100379617,1763,0,0⟩,
  ⟨100439677,1763,0,0⟩,
  ⟨100499737,1762,0,0⟩,
  ⟨100118587,1763,1,0x1352a0117⟩,
  ⟨100238707,1763,1,0x104220463⟩,
  ⟨100298767,1763,1,0x7f6604fa⟩,
  ⟨100358827,1763,2,0x51c9018e40000025a2804f9⟩,
  ⟨100388857,1763,0,0⟩,
  ⟨100418887,1763,1,0x133700544⟩,
  ⟨100478947,1763,0,0⟩,
  ⟨100028497,1763,1,0x95220529⟩
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem checked4_168 : CheckedRows 1000000000 510510 100000000 999999999 xs4 rows4_168 :=
  checkedRows_sound (w := 1763) xpos4 rule4 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def rows4_192 : List Row := [
  ⟨100125727,1763,0,0⟩,
  ⟨100245847,1763,2,0x515045980fbc000000a2e2026d⟩,
  ⟨100305907,1763,5,0x1b02a065600000070ea81754000000a4ec03eb000000378c008a8000002b36c0029⟩,
  ⟨100365967,1763,1,0x8f32405f8⟩,
  ⟨100395997,1763,2,0x249b817e00000017f6402a0⟩,
  ⟨100426027,1763,1,0xcaa001c4⟩,
  ⟨100486087,1762,1,0x176e400f3⟩,
  ⟨100035637,1763,0,0⟩,
  ⟨100074907,1763,1,0x80e00307⟩,
  ⟨100164997,1763,0,0⟩,
  ⟨100285117,1763,2,0x497b817540000009fee0060⟩,
  ⟨100345177,1763,1,0xc82a00ff⟩,
  ⟨100405237,1763,0,0⟩,
  ⟨100435267,1763,0,0⟩,
  ⟨100465297,1763,1,0x156a40692⟩,
  ⟨100014847,1763,1,0xba2000e8⟩,
  ⟨100167307,1763,0,0⟩,
  ⟨100227367,1763,1,0x84e002e4⟩,
  ⟨100287427,1763,2,0x483a814c8000000916c049b⟩,
  ⟨100317457,1763,1,0x1ba60000c⟩,
  ⟨100347487,1763,1,0x1d2a20679⟩,
  ⟨100407547,1763,1,0x90240173⟩,
  ⟨100467607,1763,3,0x14c700621000001086980d80000001516a0206⟩,
  ⟨100047187,1763,2,0x5318012b4000001352201ed⟩
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem checked4_192 : CheckedRows 1000000000 510510 100000000 999999999 xs4 rows4_192 :=
  checkedRows_sound (w := 1763) xpos4 rule4 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def rows4_216 : List Row := [
  ⟨100109557,1763,0,0⟩,
  ⟨100169617,1763,0,0⟩,
  ⟨100199647,1763,2,0x2c998198c000000dbe603b7⟩,
  ⟨100229677,1763,0,0⟩,
  ⟨100289737,1763,2,0x2f39813c000000691660090⟩,
  ⟨100349797,1763,0,0⟩,
  ⟨100439887,1763,0,0⟩,
  ⟨100049497,1763,1,0x13d62046e⟩,
  ⟨100081837,1763,0,0⟩,
  ⟨100111867,1763,1,0x162280381⟩,
  ⟨100171927,1763,2,0x4c48817840000020a260133⟩,
  ⟨100231987,1763,3,0x57ce806e2000000351c00db80000009164022f⟩,
  ⟨100322077,1763,2,0x231800548000000ec20000f⟩,
  ⟨100442197,1763,0,0⟩,
  ⟨100502257,1762,1,0x135220347⟩,
  ⟨100051807,1763,0,0⟩,
  ⟨100088767,1763,2,0x4aa9814700000009fa40511⟩,
  ⟨100148827,1763,1,0x5d200e60278⟩,
  ⟨100208887,1763,3,0x196a204ae000000203b80b880000012468002c⟩,
  ⟨100238917,1763,0,0⟩,
  ⟨100268947,1763,0,0⟩,
  ⟨100329007,1763,0,0⟩,
  ⟨100389067,1763,2,0x227981584000000baa60227⟩,
  ⟨100479157,1763,0,0⟩
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem checked4_216 : CheckedRows 1000000000 510510 100000000 999999999 xs4 rows4_216 :=
  checkedRows_sound (w := 1763) xpos4 rule4 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def rows4_240 : List Row := [
  ⟨100061257,1763,2,0x9abb813b400000159e80099⟩,
  ⟨100121317,1763,3,0x5846804f900000105880075c000000da6800e0⟩,
  ⟨100211407,1763,0,0⟩,
  ⟨100331527,1763,1,0x61cb00263⟩,
  ⟨100391587,1763,3,0x151640275000000d35880928000000aca40164⟩,
  ⟨100451647,1763,2,0x2f9901a340000026d2c01b7⟩,
  ⟨100481677,1762,0,0⟩,
  ⟨100001197,1763,3,0x159e002dd00000064ab00adc000001472a0181⟩,
  ⟨100093597,1763,0,0⟩,
  ⟨100213717,1763,1,0x1492805eb⟩,
  ⟨100273777,1763,0,0⟩,
  ⟨100333837,1763,1,0x1ba6a0611⟩,
  ⟨100363867,1763,0,0⟩,
  ⟨100393897,1763,1,0xb5a003e4⟩,
  ⟨100453957,1763,2,0x420b80634000000cab0011a⟩,
  ⟨100003507,1763,0,0⟩,
  ⟨100095907,1763,1,0xbf660058⟩,
  ⟨100155967,1763,0,0⟩,
  ⟨100216027,1763,1,0x7ea006c3⟩,
  ⟨100246057,1763,0,0⟩,
  ⟨100276087,1763,1,0xfa640347⟩,
  ⟨100336147,1763,1,0x10b2805d6⟩,
  ⟨100396207,1763,0,0⟩,
  ⟨100486297,1762,1,0x3d8e40071⟩
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem checked4_240 : CheckedRows 1000000000 510510 100000000 999999999 xs4 rows4_240 :=
  checkedRows_sound (w := 1763) xpos4 rule4 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def rows4_264 : List Row := [
  ⟨100098217,1763,0,0⟩,
  ⟨100128247,1763,2,0x3b6a014e0000000b2a20445⟩,
  ⟨100158277,1763,0,0⟩,
  ⟨100218337,1763,0,0⟩,
  ⟨100278397,1763,1,0xa2aa0341⟩,
  ⟨100368487,1763,3,0x2386a033000000027f8009f0000001f2a80084⟩,
  ⟨100488607,1762,1,0x4741aa05dc⟩,
  ⟨100038157,1763,3,0xfa6404b2000000410a0127c00000283600418⟩,
  ⟨100135177,1763,1,0x21ce2038c⟩,
  ⟨100195237,1763,1,0x1ea60021c⟩,
  ⟨100255297,1763,1,0xa36c0349⟩,
  ⟨100285327,1763,1,0xc8e602a2⟩,
  ⟨100315357,1763,0,0⟩,
  ⟨100375417,1763,0,0⟩,
  ⟨100435477,1763,1,0x126a80065⟩,
  ⟨100015057,1763,3,0x15ca0064a0000003aba012c000000114b0030e⟩,
  ⟨100082047,1763,1,0xfd6a0103⟩,
  ⟨100172137,1763,2,0x1feb01ad800000252ea030d⟩,
  ⟨100292257,1763,0,0⟩,
  ⟨100352317,1763,0,0⟩,
  ⟨100412377,1763,0,0⟩,
  ⟨100442407,1763,0,0⟩,
  ⟨100472437,1763,0,0⟩,
  ⟨100021987,1763,2,0xe2ab00cf0000000e2700106⟩
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem checked4_264 : CheckedRows 1000000000 510510 100000000 999999999 xs4 rows4_264 :=
  checkedRows_sound (w := 1763) xpos4 rule4 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def rows4_288 : List Row := [
  ⟨100064743,1763,0,0⟩,
  ⟨100124803,1763,0,0⟩,
  ⟨100184863,1763,1,0x27e6a0644⟩,
  ⟨100274953,1763,1,0x90220433⟩,
  ⟨100395073,1763,1,0xdf6603d3⟩,
  ⟨100455133,1763,0,0⟩,
  ⟨100004683,1763,1,0x15e64061b⟩,
  ⟨100034713,1763,1,0xa5e20519⟩,
  ⟨100101703,1763,2,0xb0490141800000089e40089⟩,
  ⟨100161763,1763,1,0x118660005⟩,
  ⟨100191793,1763,1,0x49b260077⟩,
  ⟨100221823,1763,4,0x247c71a00e0c0000011ba8026d0000007b3980970000001052a0152⟩,
  ⟨100281883,1763,0,0⟩,
  ⟨100341943,1763,0,0⟩,
  ⟨100432033,1763,0,0⟩,
  ⟨100041643,1763,0,0⟩,
  ⟨100080913,1763,1,0x15e7006ae⟩,
  ⟨100140973,1763,1,0x8fe60408⟩,
  ⟨100201033,1763,0,0⟩,
  ⟨100231063,1763,3,0xa52605ee0000007388012e4000000c46200e6⟩,
  ⟨100261093,1763,1,0xc56402cd⟩,
  ⟨100321153,1763,1,0xb26005ab⟩,
  ⟨100381213,1763,2,0x31e9818b4000002686201a6⟩,
  ⟨100471303,1763,2,0x25e9019ec00050d116804c8⟩
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem checked4_288 : CheckedRows 1000000000 510510 100000000 999999999 xs4 rows4_288 :=
  checkedRows_sound (w := 1763) xpos4 rule4 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def rows4_312 : List Row := [
  ⟨100083223,1763,1,0x147ae00ca⟩,
  ⟨100113253,1763,1,0xf3e20226⟩,
  ⟨100143283,1763,0,0⟩,
  ⟨100203343,1763,0,0⟩,
  ⟨100263403,1763,0,0⟩,
  ⟨100353493,1763,0,0⟩,
  ⟨100473613,1763,2,0x96360b01a000000010b2a0360⟩,
  ⟨100023163,1763,1,0x241a00072⟩,
  ⟨100085533,1763,1,0xb5a8056a⟩,
  ⟨100145593,1763,2,0x294a80a640000018222006c⟩,
  ⟨100235683,1763,1,0x8450cee05af⟩,
  ⟨100355803,1763,2,0x1fe8818c8000000db20005c⟩,
  ⟨100415863,1763,2,0xe4cc010180000014f6c03a0⟩,
  ⟨100475923,1763,1,0x9168055b⟩,
  ⟨100505953,1762,1,0x328a40587⟩,
  ⟨100025473,1763,1,0x9fa4067c⟩,
  ⟨100117873,1763,2,0x1339d9b0173c000000c5e60313⟩,
  ⟨100237993,1763,5,0x22301ae805860000008f3b010b4000001caf00349000000641b806a4000216206a00c4⟩,
  ⟨100298053,1763,0,0⟩,
  ⟨100358113,1763,1,0x9cff7680661⟩,
  ⟨100388143,1763,1,0x10e200680⟩,
  ⟨100418173,1763,0,0⟩,
  ⟨100478233,1763,0,0⟩,
  ⟨100027783,1763,2,0x27f8815540000015e600109⟩
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem checked4_312 : CheckedRows 1000000000 510510 100000000 999999999 xs4 rows4_312 :=
  checkedRows_sound (w := 1763) xpos4 rule4 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def rows4_336 : List Row := [
  ⟨100127323,1763,2,0x3aab81080000000836a024d⟩,
  ⟨100187383,1763,0,0⟩,
  ⟨100247443,1763,1,0x89e403d6⟩,
  ⟨100277473,1763,0,0⟩,
  ⟨100307503,1763,0,0⟩,
  ⟨100367563,1763,3,0x97a404060000003a580092400000a7b620036⟩,
  ⟨100427623,1763,1,0x184ae0117⟩,
  ⟨100007203,1763,1,0x17f6a04f7⟩,
  ⟨100069573,1763,2,0x3629013a400000083240443⟩,
  ⟨100129633,1763,0,0⟩,
  ⟨100159663,1763,2,0x5798016100000012e2600bc⟩,
  ⟨100189693,1763,3,0xba26061a0000006e38011f000000128620216⟩,
  ⟨100249753,1763,0,0⟩,
  ⟨100309813,1763,3,0x3562e05aa0000009bda0154c000000b9ee0491⟩,
  ⟨100399903,1763,2,0x4d6b0136c00000167f001c5⟩,
  ⟨100009513,1763,1,0xaba6025a⟩,
  ⟨100071883,1763,0,0⟩,
  ⟨100131943,1763,0,0⟩,
  ⟨100192003,1763,1,0x2ef6201aa⟩,
  ⟨100282093,1763,0,0⟩,
  ⟨100402213,1763,0,0⟩,
  ⟨100462273,1763,0,0⟩,
  ⟨100011823,1763,0,0⟩,
  ⟨100041853,1763,2,0x3e4b01360000001292003f3⟩
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem checked4_336 : CheckedRows 1000000000 510510 100000000 999999999 xs4 rows4_336 :=
  checkedRows_sound (w := 1763) xpos4 rule4 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def rows4_360 : List Row := [
  ⟨100074193,1763,2,0x366900a3c000000fef001be⟩,
  ⟨100164283,1763,0,0⟩,
  ⟨100284403,1763,2,0x7aca81648000000f1ae0060⟩,
  ⟨100344463,1763,2,0x2d9801a14000001736200d9⟩,
  ⟨100404523,1763,1,0x8a628040b⟩,
  ⟨100434553,1763,1,0x222a006df⟩,
  ⟨100464583,1763,2,0x33288100c000000f16c0201⟩,
  ⟨100014133,1763,0,0⟩,
  ⟨100081123,1763,0,0⟩,
  ⟨100111153,1763,1,0x9fee01c0⟩,
  ⟨100171213,1763,0,0⟩,
  ⟨100231273,1763,2,0x389a0115c000000a2ea00cb⟩,
  ⟨100321363,1763,1,0xfb6803ab⟩,
  ⟨100441483,1763,0,0⟩,
  ⟨100501543,1762,0,0⟩,
  ⟨100051093,1763,1,0x723a4036c⟩,
  ⟨100088053,1763,2,0x258901a600000011b66039b⟩,
  ⟨100148113,1763,1,0x508a4280682⟩,
  ⟨100208173,1763,1,0x13de40094⟩,
  ⟨100238203,1763,0,0⟩,
  ⟨100268233,1763,1,0x265a404f5⟩,
  ⟨100328293,1763,0,0⟩,
  ⟨100388353,1763,1,0x4b7a0035f⟩,
  ⟨100478443,1763,1,0xc2260519⟩
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem checked4_360 : CheckedRows 1000000000 510510 100000000 999999999 xs4 rows4_360 :=
  checkedRows_sound (w := 1763) xpos4 rule4 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def rows4_384 : List Row := [
  ⟨100094563,1763,5,0x113e6067c0000002cf90132c00000081ea02dd0000003e7b80b2000000192a0007b⟩,
  ⟨100154623,1763,1,0xb3e206b3⟩,
  ⟨100184653,1763,1,0xaba40470⟩,
  ⟨100214683,1763,1,0xa068034f⟩,
  ⟨100274743,1763,1,0x916203d0⟩,
  ⟨100334803,1763,1,0x1d62e0245⟩,
  ⟨100424893,1763,1,0x81ec052c⟩,
  ⟨100034503,1763,1,0xda6c011a⟩,
  ⟨100066843,1763,2,0x234900a04000000916201e7⟩,
  ⟨100096873,1763,0,0⟩,
  ⟨100156933,1763,1,0x89e0069b⟩,
  ⟨100216993,1763,1,0x15374e8062a⟩,
  ⟨100307083,1763,1,0x11de000a3⟩,
  ⟨100427203,1763,1,0x1910220128⟩,
  ⟨100487263,1762,1,0x109e2000ff⟩,
  ⟨100036813,1763,0,0⟩,
  ⟨100099183,1763,2,0xcf6a809ec000000892a021d⟩,
  ⟨100189273,1763,4,0x28da019480000010d2002f10000004d4a007400000013b2000d5⟩,
  ⟨100309393,1763,0,0⟩,
  ⟨100369453,1763,5,0x22a724037f00000046e800dec000000ca660362000000549b0077400000080e800bc⟩,
  ⟨100429513,1763,1,0x26864012b⟩,
  ⟨100459543,1763,0,0⟩,
  ⟨100489573,1762,1,0xf3e0063c⟩,
  ⟨100039123,1763,1,0xfd6e0295⟩
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem checked4_384 : CheckedRows 1000000000 510510 100000000 999999999 xs4 rows4_384 :=
  checkedRows_sound (w := 1763) xpos4 rule4 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def rows4_408 : List Row := [
  ⟨100071463,1763,2,0x578880754000000b9e60188⟩,
  ⟨100191583,1763,1,0xe2640065⟩,
  ⟨100251643,1763,1,0x8ba400a8⟩,
  ⟨100311703,1763,1,0xfe26c0255⟩,
  ⟨100341733,1763,2,0x1d439810ac000001b16c0361⟩,
  ⟨100371763,1763,1,0xb4ea063f⟩,
  ⟨100431823,1763,3,0x1898ee30042c00000045688089400060bfa2a01f2⟩,
  ⟨100491883,1762,0,0⟩,
  ⟨100078393,1763,2,0x84e9814040000008fe203d1⟩,
  ⟨100138453,1763,2,0x2ca98159c0000013d660119⟩,
  ⟨100228543,1763,1,0x10528041a⟩,
  ⟨100348663,1763,4,0x41a0881b5c00000114a803590000002edb80d3400000173660230⟩,
  ⟨100408723,1763,1,0x84a406d5⟩,
  ⟨100468783,1763,0,0⟩,
  ⟨100498813,1762,2,0x2ea8009e400000387b000d7⟩,
  ⟨100018333,1763,1,0x16bae0370⟩,
  ⟨100115353,1763,0,0⟩,
  ⟨100145383,1763,0,0⟩,
  ⟨100175413,1763,1,0x117a000c9⟩,
  ⟨100235473,1763,0,0⟩,
  ⟨100295533,1763,1,0x131f0032b⟩,
  ⟨100385623,1763,0,0⟩,
  ⟨100505743,1762,3,0x14de402a300017cac6a0075800000300e80185⟩,
  ⟨100055293,1763,0,0⟩
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem checked4_408 : CheckedRows 1000000000 510510 100000000 999999999 xs4 rows4_408 :=
  checkedRows_sound (w := 1763) xpos4 rule4 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def rows4_432 : List Row := [
  ⟨100091329,1763,0,0⟩,
  ⟨100181419,1763,3,0xc2e60451000000275980c4000000104e40047⟩,
  ⟨100301539,1763,1,0x9c2802f4⟩,
  ⟨100361599,1763,0,0⟩,
  ⟨100421659,1763,1,0x1336a0213⟩,
  ⟨100451689,1763,1,0x8122028e⟩,
  ⟨100481719,1762,1,0x153240660⟩,
  ⟨100031269,1763,0,0⟩,
  ⟨100070539,1763,1,0x9d6006b9⟩,
  ⟨100130599,1763,0,0⟩,
  ⟨100220689,1763,0,0⟩,
  ⟨100340809,1763,0,0⟩,
  ⟨100400869,1763,3,0x18eec04d600000022a800ec00000010a60031f⟩,
  ⟨100460929,1763,1,0x26ce8e602cb⟩,
  ⟨100490959,1762,1,0xdbe60052⟩,
  ⟨100010479,1763,0,0⟩,
  ⟨100102879,1763,0,0⟩,
  ⟨100222999,1763,4,0x21f880c40000001a42c00e90000002a8880214000001caee0076⟩,
  ⟨100283059,1763,1,0xb26806b2⟩,
  ⟨100343119,1763,3,0x180e60386000000d10c0081c000002deee00de⟩,
  ⟨100373149,1763,1,0xa2ae018f⟩,
  ⟨100403179,1763,1,0x158220347⟩,
  ⟨100463239,1763,1,0x13470014c⟩,
  ⟨100012789,1763,0,0⟩
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem checked4_432 : CheckedRows 1000000000 510510 100000000 999999999 xs4 rows4_432 :=
  checkedRows_sound (w := 1763) xpos4 rule4 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def rows4_456 : List Row := [
  ⟨100105189,1763,1,0x84e60663⟩,
  ⟨100165249,1763,1,0xc82a05ec⟩,
  ⟨100225309,1763,1,0x2afa805cf⟩,
  ⟨100255339,1763,0,0⟩,
  ⟨100285369,1763,1,0x129a4050a⟩,
  ⟨100345429,1763,0,0⟩,
  ⟨100405489,1763,1,0x95240065⟩,
  ⟨100495579,1762,1,0x3e02201f6⟩,
  ⟨100107499,1763,0,0⟩,
  ⟨100137529,1763,1,0x102a00211⟩,
  ⟨100167559,1763,1,0x97ac030e⟩,
  ⟨100227619,1763,1,0x1532a0516⟩,
  ⟨100287679,1763,0,0⟩,
  ⟨100377769,1763,0,0⟩,
  ⟨100497889,1762,0,0⟩,
  ⟨100047439,1763,1,0xc92001d1⟩,
  ⟨100144459,1763,1,0x4a0ea03e5⟩,
  ⟨100204519,1763,1,0x25be80269⟩,
  ⟨100264579,1763,2,0x858900fe00000008bb00057⟩,
  ⟨100294609,1763,0,0⟩,
  ⟨100324639,1763,2,0x537901ae8000003ef68027d⟩,
  ⟨100384699,1763,2,0x648c00f0000071bfaec001f⟩,
  ⟨100444759,1763,1,0x9fe003af⟩,
  ⟨100024339,1763,0,0⟩
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem checked4_456 : CheckedRows 1000000000 510510 100000000 999999999 xs4 rows4_456 :=
  checkedRows_sound (w := 1763) xpos4 rule4 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def rows4_480 : List Row := [
  ⟨100151599,1763,2,0x20ca00e7c00000081e2027c⟩,
  ⟨100211659,1763,0,0⟩,
  ⟨100271719,1763,2,0x413a81654000004f36e0218⟩,
  ⟨100301749,1763,2,0xdf7a01764000000a0620002⟩,
  ⟨100331779,1763,1,0x1f5a40455⟩,
  ⟨100391839,1763,3,0x1a9ea04d30000002c7900cb400000084ee0191⟩,
  ⟨100451899,1763,0,0⟩,
  ⟨100031479,1763,1,0x15e24017c⟩,
  ⟨100093849,1763,0,0⟩,
  ⟨100153909,1763,0,0⟩,
  ⟨100183939,1763,0,0⟩,
  ⟨100213969,1763,0,0⟩,
  ⟨100274029,1763,1,0x4a26806b5⟩,
  ⟨100334089,1763,1,0xf3e0030f⟩,
  ⟨100424179,1763,1,0x117a00444⟩,
  ⟨100033789,1763,2,0x6f3b013e8000003236e0249⟩,
  ⟨100070749,1763,2,0x213a8196c00000085a6037d⟩,
  ⟨100190869,1763,3,0x14264061c00000194cb8175800000180e0050e⟩,
  ⟨100250929,1763,0,0⟩,
  ⟨100310989,1763,2,0x3a59819e400000081e4002b⟩,
  ⟨100341019,1763,0,0⟩,
  ⟨100371049,1763,1,0xf3aa04ec⟩,
  ⟨100431109,1763,1,0x2e4ec00d7⟩,
  ⟨100491169,1762,3,0xc7a803730000004cda006a4000000dfa4018f⟩
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem checked4_480 : CheckedRows 1000000000 510510 100000000 999999999 xs4 rows4_480 :=
  checkedRows_sound (w := 1763) xpos4 rule4 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def rows4_504 : List Row := [
  ⟨100077679,1763,0,0⟩,
  ⟨100137739,1763,0,0⟩,
  ⟨100227829,1763,1,0xe9620536⟩,
  ⟨100347949,1763,0,0⟩,
  ⟨100408009,1763,1,0xb02200fe⟩,
  ⟨100468069,1763,0,0⟩,
  ⟨100498099,1762,2,0x332a018a400000094620618⟩,
  ⟨100017619,1763,0,0⟩,
  ⟨100116949,1763,0,0⟩,
  ⟨100177009,1763,0,0⟩,
  ⟨100267099,1763,2,0x275b0064400000edb640091⟩,
  ⟨100387219,1763,1,0x9026034e⟩,
  ⟨100447279,1763,1,0xb96c007d⟩,
  ⟨100507339,1762,1,0x89e00294⟩,
  ⟨100026859,1763,2,0x207880cf400000153e80070⟩,
  ⟨100056889,1763,1,0xa22601b6⟩,
  ⟨100149289,1763,0,0⟩,
  ⟨100269409,1763,0,0⟩,
  ⟨100329469,1763,1,0x81220095⟩,
  ⟨100389529,1763,1,0x93f35e60525⟩,
  ⟨100419559,1763,1,0xa12401a7⟩,
  ⟨100449589,1763,1,0xf6a00079⟩,
  ⟨100509649,1762,0,0⟩,
  ⟨100059199,1763,0,0⟩
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem checked4_504 : CheckedRows 1000000000 510510 100000000 999999999 xs4 rows4_504 :=
  checkedRows_sound (w := 1763) xpos4 rule4 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def rows4_528 : List Row := [
  ⟨100064029,1763,2,0x2278018dc000000fee4021a⟩,
  ⟨100124089,1763,0,0⟩,
  ⟨100184149,1763,1,0xbce80006⟩,
  ⟨100274239,1763,2,0x30ba019b800000a0e22037c⟩,
  ⟨100394359,1763,3,0x836a02de0000002ab80068c00000178600099⟩,
  ⟨100454419,1763,1,0x231a20249⟩,
  ⟨100003969,1763,1,0xb964035c⟩,
  ⟨100033999,1763,0,0⟩,
  ⟨100073269,1763,1,0xa1300581⟩,
  ⟨100103299,1763,3,0x8fea05e1000000411c004300000014f66007b⟩,
  ⟨100163359,1763,2,0x4a6a80590000007322c0099⟩,
  ⟨100223419,1763,0,0⟩,
  ⟨100313509,1763,0,0⟩,
  ⟨100433629,1763,1,0xeae405c2⟩,
  ⟨100493689,1762,1,0x3c46c6e066e⟩,
  ⟨100043239,1763,1,0x8c7002d2⟩,
  ⟨100105609,1763,0,0⟩,
  ⟨100195699,1763,1,0x10ba001d6⟩,
  ⟨100315819,1763,2,0x13a4e1a817ac0000066e640139⟩,
  ⟨100375879,1763,2,0x369a81884000000eaea0560⟩,
  ⟨100435939,1763,0,0⟩,
  ⟨100465969,1763,1,0x8c680409⟩,
  ⟨100495999,1762,1,0xa2a60688⟩,
  ⟨100045549,1763,0,0⟩
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem checked4_528 : CheckedRows 1000000000 510510 100000000 999999999 xs4 rows4_528 :=
  checkedRows_sound (w := 1763) xpos4 rule4 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def rows4_552 : List Row := [
  ⟨100077889,1763,4,0x231a01b1c000000f9e0064c000000a5e900b0c000000d9ac020d⟩,
  ⟨100198009,1763,2,0x4fe881ae00000010b260679⟩,
  ⟨100258069,1763,0,0⟩,
  ⟨100318129,1763,3,0xc22001e50000006e6b001d0000000d422005c⟩,
  ⟨100348159,1763,2,0x207b81a880000007f68058a⟩,
  ⟨100378189,1763,0,0⟩,
  ⟨100438249,1763,2,0x713c00d74000001966402ef⟩,
  ⟨100498309,1762,0,0⟩,
  ⟨100080199,1763,0,0⟩,
  ⟨100140259,1763,2,0x2d6b802f40000010be8008e⟩,
  ⟨100200319,1763,0,0⟩,
  ⟨100230349,1763,1,0xdee20279⟩,
  ⟨100260379,1763,2,0xc1bb014ac00000396a804a2⟩,
  ⟨100320439,1763,1,0xde2c03e7⟩,
  ⟨100380499,1763,2,0x20d880e1800000081280151⟩,
  ⟨100470589,1763,1,0x168e00233⟩,
  ⟨100117159,1763,0,0⟩,
  ⟨100237279,1763,2,0xa92a81528000000a2ea009d⟩,
  ⟨100297339,1763,2,0x452801928000000c8e2043d⟩,
  ⟨100357399,1763,1,0x4d2ac6e044f⟩,
  ⟨100387429,1763,0,0⟩,
  ⟨100417459,1763,1,0xfda60582⟩,
  ⟨100477519,1763,2,0x293a81b740000009164016c⟩,
  ⟨100027069,1763,1,0x1967620135⟩
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem checked4_552 : CheckedRows 1000000000 510510 100000000 999999999 xs4 rows4_552 :=
  checkedRows_sound (w := 1763) xpos4 rule4 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def all4 : List Row := rows4_0 ++ rows4_24 ++ rows4_48 ++ rows4_72 ++ rows4_96 ++ rows4_120 ++ rows4_144 ++ rows4_168 ++ rows4_192 ++ rows4_216 ++ rows4_240 ++ rows4_264 ++ rows4_288 ++ rows4_312 ++ rows4_336 ++ rows4_360 ++ rows4_384 ++ rows4_408 ++ rows4_432 ++ rows4_456 ++ rows4_480 ++ rows4_504 ++ rows4_528 ++ rows4_552
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cat4 : ∀ m, 100000000 ≤ m → m ≤ 999999999 → CatGap xs4 m := by
  apply catGap_width (d := 9) (by decide) (by decide) (by decide)
  apply bin_sound (M := 510510) (ps := [2, 3, 5, 7, 11, 13, 17]) (rows := all4)
    (by decide) (by decide +kernel) xpos4 (by decide +kernel) (by decide +kernel)
  exact (checkedRows_append (checkedRows_append (checkedRows_append (checkedRows_append (checkedRows_append (checkedRows_append (checkedRows_append (checkedRows_append (checkedRows_append (checkedRows_append (checkedRows_append (checkedRows_append (checkedRows_append (checkedRows_append (checkedRows_append (checkedRows_append (checkedRows_append (checkedRows_append (checkedRows_append (checkedRows_append (checkedRows_append (checkedRows_append (checkedRows_append checked4_0 checked4_24) checked4_48) checked4_72) checked4_96) checked4_120) checked4_144) checked4_168) checked4_192) checked4_216) checked4_240) checked4_264) checked4_288) checked4_312) checked4_336) checked4_360) checked4_384) checked4_408) checked4_432) checked4_456) checked4_480) checked4_504) checked4_528) checked4_552)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def xs5 : List ℕ := [1, 3, 7, 73, 433, 607, 13381, 37279, 4800307]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem xpos5 : ∀ x ∈ xs5, 0 < x := by simp [xs5]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def rs5 : List (ℕ × ℕ) := [(19,18),(23,12),(29,24),(31,16),(37,30),(41,13),(43,40),(47,35),(53,19),(59,52),(61,1),(67,29),(71,32),(73,7),(79,33),(83,18),(89,15),(97,96),(101,92),(103,27),(107,33),(109,45),(113,80),(127,55),(131,44),(137,20),(139,15),(149,29),(151,115),(157,125),(163,27),(167,37),(173,133),(179,90),(181,179),(191,81),(193,139),(197,19),(199,69),(211,117),(223,177),(227,192),(229,156),(233,100),(239,40),(241,77),(251,115),(257,188),(263,39),(269,150),(271,5),(277,276),(281,130),(283,90),(293,31),(307,99),(311,178),(313,179),(317,197),(331,236),(337,322),(347,328),(349,281),(353,152),(359,30),(367,113),(373,326),(379,126),(383,66),(389,326),(397,62),(401,336),(409,215),(419,212),(421,390),(431,136),(433,289),(439,28),(443,415),(449,299),(457,379),(461,131),(463,269),(467,201),(479,327),(487,338),(491,457),(499,121),(503,388),(509,479),(521,454),(523,329),(541,343),(547,461),(557,200),(563,361),(569,107),(571,460),(577,312),(587,75),(593,160),(599,159),(601,426),(607,132),(613,443),(617,59),(619,15),(631,285),(641,255),(643,221),(647,24),(653,24),(659,518),(661,94),(673,213),(677,664),(683,42),(691,517),(701,104),(709,260),(719,36),(727,247),(733,718),(739,420),(743,140),(751,402),(757,70),(761,522),(769,399),(773,171),(787,759),(797,291),(809,261),(811,755),(821,27),(823,372),(827,257),(829,253),(839,78),(853,203),(857,507),(859,641),(863,588),(877,539),(881,433),(883,448),(887,342),(907,90),(911,544),(919,585),(929,19),(937,804),(941,484),(947,123),(953,630),(967,630),(971,144),(977,604),(983,676),(991,950),(997,932)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem rule5 : (rs5).all (ruleOK 10000000000 510510 1000000000) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def rows5_0 : List Row := [
  ⟨1000090741,551,0,0⟩,
  ⟨1000180831,551,2,0xedbc006a000000085a0001d⟩,
  ⟨1000240891,551,0,0⟩,
  ⟨1000270921,551,0,0⟩,
  ⟨1000361011,550,1,0x22c88e00172⟩,
  ⟨1000391041,550,0,0⟩,
  ⟨1000421071,550,1,0x1d25b001ac⟩,
  ⟨1000000651,551,0,0⟩,
  ⟨1000123081,551,0,0⟩,
  ⟨1000153111,551,1,0xaae8007e⟩,
  ⟨1000243201,551,0,0⟩,
  ⟨1000273231,551,0,0⟩,
  ⟨1000303261,550,1,0x1c4260205⟩,
  ⟨1000393351,550,0,0⟩,
  ⟨1000483441,550,0,0⟩,
  ⟨1000063021,551,0,0⟩,
  ⟨1000102291,551,0,0⟩,
  ⟨1000162351,551,0,0⟩,
  ⟨1000192381,551,1,0xdee40112⟩,
  ⟨1000282471,550,0,0⟩,
  ⟨1000312501,550,0,0⟩,
  ⟨1000342531,550,0,0⟩,
  ⟨1000432621,550,1,0xbcea001f⟩,
  ⟨1000012201,551,0,0⟩
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem checked5_0 : CheckedRows 10000000000 510510 1000000000 1281054612 xs5 rows5_0 :=
  checkedRows_sound (w := 551) xpos5 rule5 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def rows5_24 : List Row := [
  ⟨1000169281,551,0,0⟩,
  ⟨1000259371,551,1,0x2aff000f8⟩,
  ⟨1000319431,550,2,0x594880504000524456600f6⟩,
  ⟨1000349461,550,0,0⟩,
  ⟨1000439551,550,1,0xe3e001a1⟩,
  ⟨1000469581,550,1,0xe91ae002f⟩,
  ⟨1000499611,550,0,0⟩,
  ⟨1000079191,551,0,0⟩,
  ⟨1000141561,551,0,0⟩,
  ⟨1000201621,551,0,0⟩,
  ⟨1000231651,551,0,0⟩,
  ⟨1000321741,550,0,0⟩,
  ⟨1000351771,550,0,0⟩,
  ⟨1000381801,550,0,0⟩,
  ⟨1000471891,550,1,0x8c620203⟩,
  ⟨1000051471,551,2,0x3b9980374000000892a003d⟩,
  ⟨1000116151,551,0,0⟩,
  ⟨1000146181,551,0,0⟩,
  ⟨1000236271,551,0,0⟩,
  ⟨1000326361,550,2,0x36fa00474000000fd700011⟩,
  ⟨1000416451,550,0,0⟩,
  ⟨1000476511,550,0,0⟩,
  ⟨1000506541,550,0,0⟩,
  ⟨1000086121,551,0,0⟩
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem checked5_24 : CheckedRows 10000000000 510510 1000000000 1281054612 xs5 rows5_24 :=
  checkedRows_sound (w := 551) xpos5 rule5 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def rows5_48 : List Row := [
  ⟨1000125601,551,0,0⟩,
  ⟨1000215691,551,0,0⟩,
  ⟨1000305781,550,0,0⟩,
  ⟨1000365841,550,0,0⟩,
  ⟨1000395871,550,0,0⟩,
  ⟨1000485961,550,1,0x886e011d⟩,
  ⟨1000005481,551,1,0x39ea6e00028⟩,
  ⟨1000035511,551,0,0⟩,
  ⟨1000097881,551,0,0⟩,
  ⟨1000187971,551,0,0⟩,
  ⟨1000248031,551,1,0x1046801cf⟩,
  ⟨1000278061,550,0,0⟩,
  ⟨1000368151,550,0,0⟩,
  ⟨1000398181,550,0,0⟩,
  ⟨1000428211,550,0,0⟩,
  ⟨1000007791,551,0,0⟩,
  ⟨1000132531,551,1,0x1066401bb⟩,
  ⟨1000162561,551,0,0⟩,
  ⟨1000192591,551,2,0x181ba805f400000080e4003d⟩,
  ⟨1000282681,550,1,0x9fb00168⟩,
  ⟨1000372771,550,0,0⟩,
  ⟨1000462861,550,1,0x13d6c008b⟩,
  ⟨1000012411,551,1,0x162200040⟩,
  ⟨1000042441,551,0,0⟩
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem checked5_48 : CheckedRows 10000000000 510510 1000000000 1281054612 xs5 rows5_48 :=
  checkedRows_sound (w := 551) xpos5 rule5 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def rows5_72 : List Row := [
  ⟨1000137151,551,0,0⟩,
  ⟨1000227241,551,0,0⟩,
  ⟨1000287301,550,1,0x100a401b2⟩,
  ⟨1000317331,550,1,0x8d2a012b⟩,
  ⟨1000407421,550,1,0x43e2c00b3⟩,
  ⟨1000437451,550,0,0⟩,
  ⟨1000467481,550,1,0x1186000f5⟩,
  ⟨1000047061,551,0,0⟩,
  ⟨1000109431,551,0,0⟩,
  ⟨1000169491,551,1,0x4d037aa0198⟩,
  ⟨1000199521,551,1,0xa06a01e1⟩,
  ⟨1000289611,550,2,0x2a89807a0000437d0260136⟩,
  ⟨1000319641,550,0,0⟩,
  ⟨1000349671,550,0,0⟩,
  ⟨1000439761,550,0,0⟩,
  ⟨1000019341,551,1,0x10e24006f⟩,
  ⟨1000148701,551,0,0⟩,
  ⟨1000208761,551,1,0x1472e00bf⟩,
  ⟨1000238791,551,0,0⟩,
  ⟨1000328881,550,2,0x10c029c0077c0000015562001b⟩,
  ⟨1000358911,550,0,0⟩,
  ⟨1000388941,550,0,0⟩,
  ⟨1000479031,550,0,0⟩,
  ⟨1000058611,551,0,0⟩
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem checked5_72 : CheckedRows 10000000000 510510 1000000000 1281054612 xs5 rows5_72 :=
  checkedRows_sound (w := 551) xpos5 rule5 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def rows5_96 : List Row := [
  ⟨1000093471,551,1,0x1426401a7⟩,
  ⟨1000183561,551,0,0⟩,
  ⟨1000273651,551,0,0⟩,
  ⟨1000333711,550,0,0⟩,
  ⟨1000363741,550,0,0⟩,
  ⟨1000453831,550,1,0x40eee0168⟩,
  ⟨1000483861,550,0,0⟩,
  ⟨1000003381,551,0,0⟩,
  ⟨1000155841,551,0,0⟩,
  ⟨1000215901,551,2,0x4a48007240000014264003d⟩,
  ⟨1000245931,551,0,0⟩,
  ⟨1000336021,550,0,0⟩,
  ⟨1000366051,550,0,0⟩,
  ⟨1000396081,550,0,0⟩,
  ⟨1000486171,550,0,0⟩,
  ⟨1000065751,551,1,0xca6e00f2⟩,
  ⟨1000105021,551,0,0⟩,
  ⟨1000195111,551,0,0⟩,
  ⟨1000255171,551,0,0⟩,
  ⟨1000285201,550,1,0x56d20018a⟩,
  ⟨1000375291,550,1,0xc9a400e0⟩,
  ⟨1000405321,550,0,0⟩,
  ⟨1000435351,550,0,0⟩,
  ⟨1000014931,551,0,0⟩
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem checked5_96 : CheckedRows 10000000000 510510 1000000000 1281054612 xs5 rows5_96 :=
  checkedRows_sound (w := 551) xpos5 rule5 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def rows5_120 : List Row := [
  ⟨1000172011,551,0,0⟩,
  ⟨1000262101,551,0,0⟩,
  ⟨1000352191,550,0,0⟩,
  ⟨1000412251,550,0,0⟩,
  ⟨1000442281,550,0,0⟩,
  ⟨1000021861,551,0,0⟩,
  ⟨1000051891,551,0,0⟩,
  ⟨1000081921,551,0,0⟩,
  ⟨1000144291,551,0,0⟩,
  ⟨1000234381,551,0,0⟩,
  ⟨1000294441,550,0,0⟩,
  ⟨1000324471,550,0,0⟩,
  ⟨1000414561,550,0,0⟩,
  ⟨1000444591,550,0,0⟩,
  ⟨1000474621,550,0,0⟩,
  ⟨1000054201,551,0,0⟩,
  ⟨1000178941,551,0,0⟩,
  ⟨1000208971,551,0,0⟩,
  ⟨1000239001,551,0,0⟩,
  ⟨1000329091,550,0,0⟩,
  ⟨1000419181,550,0,0⟩,
  ⟨1000509271,550,0,0⟩,
  ⟨1000058821,551,1,0xaee000f8⟩,
  ⟨1000088851,551,0,0⟩
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem checked5_120 : CheckedRows 10000000000 510510 1000000000 1281054612 xs5 rows5_120 :=
  checkedRows_sound (w := 551) xpos5 rule5 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def rows5_144 : List Row := [
  ⟨1000122157,551,0,0⟩,
  ⟨1000212247,551,0,0⟩,
  ⟨1000272307,551,0,0⟩,
  ⟨1000302337,550,0,0⟩,
  ⟨1000392427,550,0,0⟩,
  ⟨1000422457,550,0,0⟩,
  ⟨1000452487,550,1,0x168ec0060⟩,
  ⟨1000032067,551,0,0⟩,
  ⟨1000156807,551,0,0⟩,
  ⟨1000186837,551,0,0⟩,
  ⟨1000216867,551,1,0x8c6c013d⟩,
  ⟨1000306957,550,0,0⟩,
  ⟨1000397047,550,1,0x8a9c8ec01aa⟩,
  ⟨1000487137,550,0,0⟩,
  ⟨1000036687,551,0,0⟩,
  ⟨1000066717,551,1,0x153200199⟩,
  ⟨1000099057,551,0,0⟩,
  ⟨1000189147,551,0,0⟩,
  ⟨1000279237,550,1,0x1082a0101⟩,
  ⟨1000369327,550,0,0⟩,
  ⟨1000429387,550,0,0⟩,
  ⟨1000459417,550,0,0⟩,
  ⟨1000038997,551,1,0x3dfa6010e⟩,
  ⟨1000069027,551,0,0⟩
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem checked5_144 : CheckedRows 10000000000 510510 1000000000 1281054612 xs5 rows5_144 :=
  checkedRows_sound (w := 551) xpos5 rule5 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def rows5_168 : List Row := [
  ⟨1000108297,551,0,0⟩,
  ⟨1000138327,551,1,0xf1ba60005⟩,
  ⟨1000228417,551,1,0xbaa40154⟩,
  ⟨1000318507,550,0,0⟩,
  ⟨1000408597,550,1,0xfa6a0223⟩,
  ⟨1000468657,550,1,0x80d1428011c⟩,
  ⟨1000498687,550,2,0x3a590068000000bf2a000a7⟩,
  ⟨1000078267,551,0,0⟩,
  ⟨1000115227,551,0,0⟩,
  ⟨1000145257,551,0,0⟩,
  ⟨1000235347,551,0,0⟩,
  ⟨1000265377,551,1,0xc56a01ef⟩,
  ⟨1000295407,550,0,0⟩,
  ⟨1000385497,550,0,0⟩,
  ⟨1000475587,550,1,0x902001dc⟩,
  ⟨1000055167,551,0,0⟩,
  ⟨1000117537,551,1,0x3c80260004f⟩,
  ⟨1000147567,551,2,0x3c67c4a80634000000a4e0009f⟩,
  ⟨1000177597,551,1,0x962400a9⟩,
  ⟨1000267687,551,0,0⟩,
  ⟨1000357777,550,1,0x405ec2a010c⟩,
  ⟨1000447867,550,0,0⟩,
  ⟨1000507927,550,1,0xa4e200ab⟩,
  ⟨1000027447,551,0,0⟩
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem checked5_168 : CheckedRows 10000000000 510510 1000000000 1281054612 xs5 rows5_168 :=
  checkedRows_sound (w := 551) xpos5 rule5 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def rows5_192 : List Row := [
  ⟨1000124677,551,1,0x147200060⟩,
  ⟨1000154707,551,1,0x81b680116⟩,
  ⟨1000184737,551,0,0⟩,
  ⟨1000274827,550,0,0⟩,
  ⟨1000364917,550,1,0x163620094⟩,
  ⟨1000455007,550,0,0⟩,
  ⟨1000004557,551,1,0x95300131⟩,
  ⟨1000034587,551,0,0⟩,
  ⟨1000101577,551,1,0x926a0169⟩,
  ⟨1000161637,551,0,0⟩,
  ⟨1000191667,551,0,0⟩,
  ⟨1000281757,550,0,0⟩,
  ⟨1000311787,550,0,0⟩,
  ⟨1000341817,550,0,0⟩,
  ⟨1000431907,550,0,0⟩,
  ⟨1000011487,551,0,0⟩,
  ⟨1000163947,551,0,0⟩,
  ⟨1000193977,551,0,0⟩,
  ⟨1000224007,551,1,0x7f5b000a7⟩,
  ⟨1000314097,550,1,0x115a6002d⟩,
  ⟨1000404187,550,0,0⟩,
  ⟨1000494277,550,0,0⟩,
  ⟨1000043827,551,0,0⟩,
  ⟨1000073857,551,0,0⟩
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem checked5_192 : CheckedRows 10000000000 510510 1000000000 1281054612 xs5 rows5_192 :=
  checkedRows_sound (w := 551) xpos5 rule5 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def rows5_216 : List Row := [
  ⟨1000168567,551,2,0x32a88024c000000eda00075⟩,
  ⟨1000258657,551,0,0⟩,
  ⟨1000318717,550,0,0⟩,
  ⟨1000348747,550,0,0⟩,
  ⟨1000438837,550,0,0⟩,
  ⟨1000468867,550,1,0xd06200c0⟩,
  ⟨1000498897,550,0,0⟩,
  ⟨1000078477,551,1,0x1582a0090⟩,
  ⟨1000113127,551,0,0⟩,
  ⟨1000203217,551,0,0⟩,
  ⟨1000233247,551,0,0⟩,
  ⟨1000263277,551,0,0⟩,
  ⟨1000353367,550,1,0x3f0a80037⟩,
  ⟨1000443457,550,0,0⟩,
  ⟨1000023037,551,0,0⟩,
  ⟨1000083097,551,0,0⟩,
  ⟨1000115437,551,0,0⟩,
  ⟨1000145467,551,0,0⟩,
  ⟨1000235557,551,0,0⟩,
  ⟨1000325647,550,0,0⟩,
  ⟨1000415737,550,1,0x79be20189⟩,
  ⟨1000475797,550,0,0⟩,
  ⟨1000505827,550,0,0⟩,
  ⟨1000085407,551,0,0⟩
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem checked5_216 : CheckedRows 10000000000 510510 1000000000 1281054612 xs5 rows5_216 :=
  checkedRows_sound (w := 551) xpos5 rule5 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def rows5_240 : List Row := [
  ⟨1000090237,551,0,0⟩,
  ⟨1000120267,551,0,0⟩,
  ⟨1000210357,551,0,0⟩,
  ⟨1000240387,551,0,0⟩,
  ⟨1000270417,551,1,0x16ca6009b⟩,
  ⟨1000360507,550,1,0x3aeb000b0⟩,
  ⟨1000450597,550,1,0xcaa00009⟩,
  ⟨1000030177,551,0,0⟩,
  ⟨1000124887,551,0,0⟩,
  ⟨1000214977,551,0,0⟩,
  ⟨1000305067,550,0,0⟩,
  ⟨1000365127,550,1,0x88ac010a⟩,
  ⟨1000395157,550,2,0x3069801c400056080a00031⟩,
  ⟨1000485247,550,0,0⟩,
  ⟨1000004767,551,1,0x214640087⟩,
  ⟨1000034797,551,0,0⟩,
  ⟨1000129507,551,0,0⟩,
  ⟨1000159537,551,1,0x497640113⟩,
  ⟨1000249627,551,1,0x10be800da⟩,
  ⟨1000279657,550,0,0⟩,
  ⟨1000309687,550,0,0⟩,
  ⟨1000399777,550,1,0x16f64007f⟩,
  ⟨1000489867,550,1,0x3b4ee0052⟩,
  ⟨1000069447,551,0,0⟩
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem checked5_240 : CheckedRows 10000000000 510510 1000000000 1281054612 xs5 rows5_240 :=
  checkedRows_sound (w := 551) xpos5 rule5 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def rows5_264 : List Row := [
  ⟨1000131817,551,1,0xa3660079⟩,
  ⟨1000161847,551,0,0⟩,
  ⟨1000191877,551,0,0⟩,
  ⟨1000281967,550,1,0x5dd600182⟩,
  ⟨1000372057,550,0,0⟩,
  ⟨1000462147,550,1,0x81e80194⟩,
  ⟨1000011697,551,0,0⟩,
  ⟨1000041727,551,0,0⟩,
  ⟨1000171087,551,0,0⟩,
  ⟨1000201117,551,0,0⟩,
  ⟨1000231147,551,2,0x5a3b0027400000129ea007e⟩,
  ⟨1000321237,550,1,0xa1240215⟩,
  ⟨1000411327,550,0,0⟩,
  ⟨1000501417,550,0,0⟩,
  ⟨1000050967,551,1,0x10b2201de⟩,
  ⟨1000080997,551,1,0xfc2801c7⟩,
  ⟨1000147987,551,0,0⟩,
  ⟨1000208047,551,0,0⟩,
  ⟨1000238077,551,1,0x1b8e60123⟩,
  ⟨1000328167,550,0,0⟩,
  ⟨1000358197,550,0,0⟩,
  ⟨1000388227,550,0,0⟩,
  ⟨1000478317,550,0,0⟩,
  ⟨1000057897,551,0,0⟩
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem checked5_264 : CheckedRows 10000000000 510510 1000000000 1281054612 xs5 rows5_264 :=
  checkedRows_sound (w := 551) xpos5 rule5 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def rows5_288 : List Row := [
  ⟨1000149163,551,1,0xc5e001b3⟩,
  ⟨1000239253,551,0,0⟩,
  ⟨1000329343,550,1,0x7fa4015f⟩,
  ⟨1000389403,550,1,0xba200014⟩,
  ⟨1000419433,550,0,0⟩,
  ⟨1000509523,550,0,0⟩,
  ⟨1000029043,551,0,0⟩,
  ⟨1000059073,551,0,0⟩,
  ⟨1000121443,551,0,0⟩,
  ⟨1000211533,551,0,0⟩,
  ⟨1000271593,551,1,0x16ca80017⟩,
  ⟨1000301623,550,1,0x1e4ae000b⟩,
  ⟨1000391713,550,1,0x2b9aa00a1⟩,
  ⟨1000421743,550,0,0⟩,
  ⟨1000451773,550,0,0⟩,
  ⟨1000031353,551,1,0xe6e00083⟩,
  ⟨1000160713,551,0,0⟩,
  ⟨1000250803,551,0,0⟩,
  ⟨1000310863,550,1,0xe12a01ff⟩,
  ⟨1000340893,550,0,0⟩,
  ⟨1000430983,550,0,0⟩,
  ⟨1000461013,550,0,0⟩,
  ⟨1000491043,550,0,0⟩,
  ⟨1000070623,551,0,0⟩
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem checked5_288 : CheckedRows 10000000000 510510 1000000000 1281054612 xs5 rows5_288 :=
  checkedRows_sound (w := 551) xpos5 rule5 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def rows5_312 : List Row := [
  ⟨1000107583,551,0,0⟩,
  ⟨1000137613,551,0,0⟩,
  ⟨1000227703,551,0,0⟩,
  ⟨1000317793,550,1,0x257ec0012⟩,
  ⟨1000407883,550,0,0⟩,
  ⟨1000467943,550,0,0⟩,
  ⟨1000497973,550,0,0⟩,
  ⟨1000077553,551,0,0⟩,
  ⟨1000109893,551,0,0⟩,
  ⟨1000199983,551,0,0⟩,
  ⟨1000290073,550,0,0⟩,
  ⟨1000350133,550,0,0⟩,
  ⟨1000380163,550,0,0⟩,
  ⟨1000470253,550,0,0⟩,
  ⟨1000500283,550,0,0⟩,
  ⟨1000019803,551,0,0⟩,
  ⟨1000114513,551,0,0⟩,
  ⟨1000144543,551,1,0x84ee0075⟩,
  ⟨1000234633,551,1,0xf6a0008b⟩,
  ⟨1000264663,551,0,0⟩,
  ⟨1000294693,550,0,0⟩,
  ⟨1000384783,550,0,0⟩,
  ⟨1000474873,550,0,0⟩,
  ⟨1000054453,551,0,0⟩
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem checked5_312 : CheckedRows 10000000000 510510 1000000000 1281054612 xs5 rows5_312 :=
  checkedRows_sound (w := 551) xpos5 rule5 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def rows5_336 : List Row := [
  ⟨1000123963,551,0,0⟩,
  ⟨1000153993,551,0,0⟩,
  ⟨1000184023,551,1,0xa2260019⟩,
  ⟨1000274113,550,2,0xca8b0066c00000460640154⟩,
  ⟨1000364203,550,2,0x3a7a0088c000cec086c0063⟩,
  ⟨1000454293,550,0,0⟩,
  ⟨1000003843,551,0,0⟩,
  ⟨1000033873,551,1,0xf3a6012e⟩,
  ⟨1000156303,551,0,0⟩,
  ⟨1000246393,551,0,0⟩,
  ⟨1000336483,550,0,0⟩,
  ⟨1000396543,550,0,0⟩,
  ⟨1000426573,550,0,0⟩,
  ⟨1000006153,551,0,0⟩,
  ⟨1000036183,551,2,0x2cfa005d0000000aaec0122⟩,
  ⟨1000066213,551,0,0⟩,
  ⟨1000100863,551,0,0⟩,
  ⟨1000160923,551,1,0x2176000ba⟩,
  ⟨1000190953,551,0,0⟩,
  ⟨1000281043,550,0,0⟩,
  ⟨1000311073,550,1,0xc0e80214⟩,
  ⟨1000341103,550,0,0⟩,
  ⟨1000431193,550,0,0⟩,
  ⟨1000010773,551,1,0x3826c00a5⟩
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem checked5_336 : CheckedRows 10000000000 510510 1000000000 1281054612 xs5 rows5_336 :=
  checkedRows_sound (w := 551) xpos5 rule5 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def rows5_360 : List Row := [
  ⟨1000105483,551,0,0⟩,
  ⟨1000195573,551,1,0x20e6e00f8⟩,
  ⟨1000285663,550,1,0x153e6001f⟩,
  ⟨1000375753,550,0,0⟩,
  ⟨1000435813,550,0,0⟩,
  ⟨1000465843,550,0,0⟩,
  ⟨1000045423,551,0,0⟩,
  ⟨1000075453,551,0,0⟩,
  ⟨1000167853,551,0,0⟩,
  ⟨1000257943,551,0,0⟩,
  ⟨1000318003,550,1,0x1492801fb⟩,
  ⟨1000348033,550,0,0⟩,
  ⟨1000438123,550,0,0⟩,
  ⟨1000468153,550,0,0⟩,
  ⟨1000498183,550,0,0⟩,
  ⟨1000077763,551,0,0⟩,
  ⟨1000117033,551,0,0⟩,
  ⟨1000207123,551,1,0xa192a0125⟩,
  ⟨1000297213,550,0,0⟩,
  ⟨1000357273,550,1,0xc46400c8⟩,
  ⟨1000387303,550,0,0⟩,
  ⟨1000477393,550,0,0⟩,
  ⟨1000507423,550,0,0⟩,
  ⟨1000026943,551,0,0⟩
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem checked5_360 : CheckedRows 10000000000 510510 1000000000 1281054612 xs5 rows5_360 :=
  checkedRows_sound (w := 551) xpos5 rule5 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def rows5_384 : List Row := [
  ⟨1000091203,551,0,0⟩,
  ⟨1000181293,551,0,0⟩,
  ⟨1000271383,551,1,0x1822a0061⟩,
  ⟨1000361473,550,1,0x93a800f1⟩,
  ⟨1000421533,550,0,0⟩,
  ⟨1000451563,550,0,0⟩,
  ⟨1000031143,551,0,0⟩,
  ⟨1000061173,551,0,0⟩,
  ⟨1000153573,551,0,0⟩,
  ⟨1000243663,551,1,0x87ec0133⟩,
  ⟨1000303723,550,0,0⟩,
  ⟨1000333753,550,1,0x5c5cca80167⟩,
  ⟨1000423843,550,0,0⟩,
  ⟨1000453873,550,0,0⟩,
  ⟨1000483903,550,0,0⟩,
  ⟨1000063483,551,0,0⟩,
  ⟨1000098133,551,0,0⟩,
  ⟨1000188223,551,0,0⟩,
  ⟨1000218253,551,4,0x1ee4c004f4000000f16a01330000002c7b000540000007f600010⟩,
  ⟨1000248283,551,1,0x80e801de⟩,
  ⟨1000338373,550,0,0⟩,
  ⟨1000428463,550,1,0x100aa0129⟩,
  ⟨1000008043,551,0,0⟩,
  ⟨1000068103,551,0,0⟩
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem checked5_384 : CheckedRows 10000000000 510510 1000000000 1281054612 xs5 rows5_384 :=
  checkedRows_sound (w := 551) xpos5 rule5 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def rows5_408 : List Row := [
  ⟨1000102753,551,0,0⟩,
  ⟨1000192843,551,0,0⟩,
  ⟨1000282933,550,0,0⟩,
  ⟨1000342993,550,0,0⟩,
  ⟨1000373023,550,0,0⟩,
  ⟨1000463113,550,0,0⟩,
  ⟨1000493143,550,0,0⟩,
  ⟨1000012663,551,0,0⟩,
  ⟨1000165123,551,1,0x89e800c7⟩,
  ⟨1000225183,551,1,0xfee20100⟩,
  ⟨1000255213,551,0,0⟩,
  ⟨1000345303,550,0,0⟩,
  ⟨1000375333,550,1,0x136de800e4⟩,
  ⟨1000405363,550,0,0⟩,
  ⟨1000495453,550,0,0⟩,
  ⟨1000075033,551,0,0⟩,
  ⟨1000114303,551,1,0x9c2c0028⟩,
  ⟨1000204393,551,0,0⟩,
  ⟨1000264453,551,0,0⟩,
  ⟨1000294483,550,0,0⟩,
  ⟨1000384573,550,0,0⟩,
  ⟨1000414603,550,0,0⟩,
  ⟨1000444633,550,0,0⟩,
  ⟨1000024213,551,0,0⟩
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem checked5_408 : CheckedRows 10000000000 510510 1000000000 1281054612 xs5 rows5_408 :=
  checkedRows_sound (w := 551) xpos5 rule5 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def rows5_432 : List Row := [
  ⟨1000090279,551,2,0x22eb008840000007fa80198⟩,
  ⟨1000180369,551,0,0⟩,
  ⟨1000210399,551,0,0⟩,
  ⟨1000240429,551,0,0⟩,
  ⟨1000330519,550,0,0⟩,
  ⟨1000420609,550,0,0⟩,
  ⟨1000000189,551,0,0⟩,
  ⟨1000060249,551,0,0⟩,
  ⟨1000157269,551,0,0⟩,
  ⟨1000217329,551,2,0x76d80037000000095260069⟩,
  ⟨1000247359,551,0,0⟩,
  ⟨1000337449,550,0,0⟩,
  ⟨1000367479,550,0,0⟩,
  ⟨1000397509,550,0,0⟩,
  ⟨1000487599,550,0,0⟩,
  ⟨1000067179,551,2,0xd44b004f0000001aaac0030⟩,
  ⟨1000099519,551,2,0xcba9380066c000000c2e4012a⟩,
  ⟨1000129549,551,1,0x11f240207⟩,
  ⟨1000219639,551,2,0x5798007b00000016a24006a⟩,
  ⟨1000249669,551,0,0⟩,
  ⟨1000279699,550,0,0⟩,
  ⟨1000369789,550,0,0⟩,
  ⟨1000459879,550,1,0x88ac0223⟩,
  ⟨1000039459,551,0,0⟩
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem checked5_432 : CheckedRows 10000000000 510510 1000000000 1281054612 xs5 rows5_432 :=
  checkedRows_sound (w := 551) xpos5 rule5 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def rows5_456 : List Row := [
  ⟨1000134169,551,0,0⟩,
  ⟨1000224259,551,0,0⟩,
  ⟨1000314349,550,2,0x23fa80680000000ea2e0019⟩,
  ⟨1000374409,550,0,0⟩,
  ⟨1000404439,550,0,0⟩,
  ⟨1000494529,550,0,0⟩,
  ⟨1000014049,551,0,0⟩,
  ⟨1000044079,551,0,0⟩,
  ⟨1000138789,551,0,0⟩,
  ⟨1000168819,551,0,0⟩,
  ⟨1000258909,551,0,0⟩,
  ⟨1000288939,550,0,0⟩,
  ⟨1000318969,550,0,0⟩,
  ⟨1000409059,550,0,0⟩,
  ⟨1000499149,550,0,0⟩,
  ⟨1000078729,551,0,0⟩,
  ⟨1000141099,551,0,0⟩,
  ⟨1000171129,551,0,0⟩,
  ⟨1000201159,551,2,0x366b8068c0000013c600109⟩,
  ⟨1000291249,550,0,0⟩,
  ⟨1000381339,550,0,0⟩,
  ⟨1000471429,550,0,0⟩,
  ⟨1000020979,551,2,0x4b8a003a800000085a00062⟩,
  ⟨1000051009,551,1,0xc766c0045⟩
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem checked5_456 : CheckedRows 10000000000 510510 1000000000 1281054612 xs5 rows5_456 :=
  checkedRows_sound (w := 551) xpos5 rule5 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def rows5_480 : List Row := [
  ⟨1000090489,551,0,0⟩,
  ⟨1000180579,551,0,0⟩,
  ⟨1000270669,551,0,0⟩,
  ⟨1000360759,550,0,0⟩,
  ⟨1000420819,550,0,0⟩,
  ⟨1000450849,550,0,0⟩,
  ⟨1000030429,551,1,0x1f5a60222⟩,
  ⟨1000060459,551,1,0x108240051⟩,
  ⟨1000125139,551,1,0x9fa40192⟩,
  ⟨1000185199,551,1,0x16ae20171⟩,
  ⟨1000215229,551,1,0x6f5b22c013a⟩,
  ⟨1000305319,550,1,0xd3a200fe⟩,
  ⟨1000335349,550,0,0⟩,
  ⟨1000365379,550,1,0x97a401a9⟩,
  ⟨1000455469,550,0,0⟩,
  ⟨1000035049,551,0,0⟩,
  ⟨1000097419,551,0,0⟩,
  ⟨1000187509,551,1,0x781ac020d⟩,
  ⟨1000217539,551,0,0⟩,
  ⟨1000247569,551,0,0⟩,
  ⟨1000337659,550,0,0⟩,
  ⟨1000427749,550,0,0⟩,
  ⟨1000007329,551,0,0⟩,
  ⟨1000067389,551,0,0⟩
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem checked5_480 : CheckedRows 10000000000 510510 1000000000 1281054612 xs5 rows5_480 :=
  checkedRows_sound (w := 551) xpos5 rule5 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def rows5_504 : List Row := [
  ⟨1000106659,551,0,0⟩,
  ⟨1000136689,551,0,0⟩,
  ⟨1000226779,551,0,0⟩,
  ⟨1000256809,551,0,0⟩,
  ⟨1000286839,550,0,0⟩,
  ⟨1000376929,550,1,0x1bca800a2⟩,
  ⟨1000467019,550,1,0xb926019e⟩,
  ⟨1000046599,551,0,0⟩,
  ⟨1000113589,551,0,0⟩,
  ⟨1000203679,551,1,0xd0680132⟩,
  ⟨1000263739,551,1,0xec2c00fb⟩,
  ⟨1000293769,550,0,0⟩,
  ⟨1000383859,550,0,0⟩,
  ⟨1000413889,550,0,0⟩,
  ⟨1000443919,550,2,0x96f80034400000160660013⟩,
  ⟨1000023499,551,0,0⟩,
  ⟨1000145929,551,0,0⟩,
  ⟨1000175959,551,0,0⟩,
  ⟨1000266049,551,1,0x62ce80208⟩,
  ⟨1000296079,550,1,0xaa200157⟩,
  ⟨1000326109,550,0,0⟩,
  ⟨1000416199,550,1,0x1502400d3⟩,
  ⟨1000506289,550,0,0⟩,
  ⟨1000085869,551,1,0x9c24020d⟩
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem checked5_504 : CheckedRows 10000000000 510510 1000000000 1281054612 xs5 rows5_504 :=
  checkedRows_sound (w := 551) xpos5 rule5 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def rows5_528 : List Row := [
  ⟨1000093009,551,1,0x102a80196⟩,
  ⟨1000153069,551,1,0xe3e001f3⟩,
  ⟨1000183099,551,1,0xf1a800bc⟩,
  ⟨1000273189,551,0,0⟩,
  ⟨1000303219,550,0,0⟩,
  ⟨1000333249,550,1,0x18da001f1⟩,
  ⟨1000423339,550,0,0⟩,
  ⟨1000002919,551,0,0⟩,
  ⟨1000159999,551,1,0xa4d0e66017c⟩,
  ⟨1000250089,551,1,0xb2a800b1⟩,
  ⟨1000310149,550,1,0x153e00042⟩,
  ⟨1000340179,550,0,0⟩,
  ⟨1000430269,550,1,0x765b00059⟩,
  ⟨1000460299,550,0,0⟩,
  ⟨1000490329,550,0,0⟩,
  ⟨1000069909,551,0,0⟩,
  ⟨1000132279,551,0,0⟩,
  ⟨1000192339,551,0,0⟩,
  ⟨1000222369,551,2,0x24eb8088c000001bce40067⟩,
  ⟨1000312459,550,0,0⟩,
  ⟨1000342489,550,0,0⟩,
  ⟨1000372519,550,0,0⟩,
  ⟨1000462609,550,1,0x892a019b⟩,
  ⟨1000042189,551,0,0⟩
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem checked5_528 : CheckedRows 10000000000 510510 1000000000 1281054612 xs5 rows5_528 :=
  checkedRows_sound (w := 551) xpos5 rule5 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def rows5_552 : List Row := [
  ⟨1000106869,551,0,0⟩,
  ⟨1000136899,551,0,0⟩,
  ⟨1000226989,551,0,0⟩,
  ⟨1000317079,550,0,0⟩,
  ⟨1000407169,550,0,0⟩,
  ⟨1000467229,550,1,0x1686ac01dd⟩,
  ⟨1000497259,550,1,0x10d240045⟩,
  ⟨1000076839,551,0,0⟩,
  ⟨1000171549,551,0,0⟩,
  ⟨1000231609,551,0,0⟩,
  ⟨1000261639,551,1,0x2c9ea0046⟩,
  ⟨1000351729,550,0,0⟩,
  ⟨1000381759,550,0,0⟩,
  ⟨1000411789,550,1,0xa52200be⟩,
  ⟨1000501879,550,0,0⟩,
  ⟨1000081459,551,1,0xa22c01a5⟩,
  ⟨1000113799,551,1,0x1f6680220⟩,
  ⟨1000143829,551,0,0⟩,
  ⟨1000233919,551,0,0⟩,
  ⟨1000263949,551,2,0xf3cfea00650000000fc2e0131⟩,
  ⟨1000293979,550,0,0⟩,
  ⟨1000384069,550,0,0⟩,
  ⟨1000474159,550,1,0x156a60186⟩,
  ⟨1000053739,551,1,0xe8a60000⟩
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem checked5_552 : CheckedRows 10000000000 510510 1000000000 1281054612 xs5 rows5_552 :=
  checkedRows_sound (w := 551) xpos5 rule5 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def all5 : List Row := rows5_0 ++ rows5_24 ++ rows5_48 ++ rows5_72 ++ rows5_96 ++ rows5_120 ++ rows5_144 ++ rows5_168 ++ rows5_192 ++ rows5_216 ++ rows5_240 ++ rows5_264 ++ rows5_288 ++ rows5_312 ++ rows5_336 ++ rows5_360 ++ rows5_384 ++ rows5_408 ++ rows5_432 ++ rows5_456 ++ rows5_480 ++ rows5_504 ++ rows5_528 ++ rows5_552
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cat5 : ∀ m, 1000000000 ≤ m → m ≤ 1281054612 → CatGap xs5 m := by
  apply catGap_width (d := 10) (by decide) (by decide) (by decide)
  apply bin_sound (M := 510510) (ps := [2, 3, 5, 7, 11, 13, 17]) (rows := all5)
    (by decide) (by decide +kernel) xpos5 (by decide +kernel) (by decide +kernel)
  exact (checkedRows_append (checkedRows_append (checkedRows_append (checkedRows_append (checkedRows_append (checkedRows_append (checkedRows_append (checkedRows_append (checkedRows_append (checkedRows_append (checkedRows_append (checkedRows_append (checkedRows_append (checkedRows_append (checkedRows_append (checkedRows_append (checkedRows_append (checkedRows_append (checkedRows_append (checkedRows_append (checkedRows_append (checkedRows_append (checkedRows_append checked5_0 checked5_24) checked5_48) checked5_72) checked5_96) checked5_120) checked5_144) checked5_168) checked5_192) checked5_216) checked5_240) checked5_264) checked5_288) checked5_312) checked5_336) checked5_360) checked5_384) checked5_408) checked5_432) checked5_456) checked5_480) checked5_504) checked5_528) checked5_552)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def xs6 : List ℕ := [1, 3, 7, 73, 433, 607, 13381, 37279]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem xpos6 : ∀ x ∈ xs6, 0 < x := by simp [xs6]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def rs6 : List (ℕ × ℕ) := [(11,1),(13,7),(17,3),(19,1),(23,8),(29,25),(31,22),(37,3),(41,33),(43,17),(47,15),(53,26),(59,34),(61,52),(67,15),(71,47),(73,8),(79,38),(83,17),(89,64),(97,91),(101,38),(103,26),(107,80),(109,68),(113,7),(127,101),(131,68),(137,122),(139,47),(149,22),(151,64),(157,80),(163,111),(167,101),(173,159),(179,52),(181,25),(191,181),(193,159),(197,91),(199,181),(211,210),(223,120),(227,40),(229,12),(233,81),(239,206),(241,171),(251,202),(257,82),(263,129),(269,155),(271,231),(277,62),(281,186),(283,31),(293,60),(307,288),(311,117),(313,79),(317,237),(331,93),(337,268),(347,309),(349,118),(353,274),(359,53),(367,187),(373,254),(379,74),(383,352),(389,113),(397,259),(401,380),(409,372),(419,2),(421,419),(431,39),(433,233),(439,23),(443,154),(449,387),(457,37),(461,371),(463,183),(467,149),(479,276),(487,109),(491,325),(499,240),(503,103),(509,366),(521,196),(523,132),(541,152),(547,435),(557,496),(563,437),(569,84),(571,242),(577,294),(587,355),(593,545),(599,174),(601,83),(607,396),(613,505),(617,285),(619,563),(631,628),(641,58),(643,346),(647,114),(653,227),(659,568),(661,469),(673,266),(677,216),(683,335),(691,589),(701,464),(709,341),(719,517),(727,682),(733,185),(739,461),(743,46),(751,211),(757,602),(761,395),(769,260),(773,600),(787,401),(797,482),(809,235),(811,112),(821,778),(823,678),(827,382),(829,754),(839,4),(853,459),(857,151),(859,45),(863,300),(877,71),(881,709),(883,349),(887,283),(907,203),(911,603),(919,442),(929,668),(937,879),(941,354),(947,708),(953,59),(967,769),(971,504),(977,870),(983,763),(991,420),(997,508)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem rule6 : (rs6).all (ruleOK 100000 210 37280) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def rows6_0 : List Row := [
  ⟨37321,299,0,0⟩,
  ⟨37447,298,0,0⟩,
  ⟨37363,299,0,0⟩,
  ⟨37489,298,1,0x120ac006c⟩
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem checked6_0 : CheckedRows 100000 210 37280 99999 xs6 rows6_0 :=
  checkedRows_sound (w := 299) xpos6 rule6 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def all6 : List Row := rows6_0
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cat6 : ∀ m, 37280 ≤ m → m ≤ 99999 → CatGap xs6 m := by
  apply catGap_width (d := 5) (by decide) (by decide) (by decide)
  apply bin_sound (M := 210) (ps := [2, 3, 5, 7]) (rows := all6)
    (by decide) (by decide +kernel) xpos6 (by decide +kernel) (by decide +kernel)
  exact checked6_0
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def xs7 : List ℕ := [1, 3, 7, 73, 433, 607, 13381, 37279]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem xpos7 : ∀ x ∈ xs7, 0 < x := by simp [xs7]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def rs7 : List (ℕ × ℕ) := [(17,15),(19,2),(23,20),(29,2),(31,24),(37,29),(41,16),(43,35),(47,31),(53,5),(59,58),(61,17),(67,24),(71,47),(73,46),(79,8),(83,57),(89,77),(97,80),(101,49),(103,47),(107,26),(109,2),(113,4),(127,46),(131,93),(137,66),(139,116),(149,46),(151,143),(157,84),(163,133),(167,128),(173,12),(179,98),(181,147),(191,40),(193,47),(197,126),(199,178),(211,90),(223,110),(227,86),(229,133),(233,69),(239,202),(241,104),(251,198),(257,112),(263,137),(269,129),(271,85),(277,260),(281,243),(283,115),(293,234),(307,148),(311,227),(313,226),(317,179),(331,40),(337,82),(347,24),(349,240),(353,113),(359,151),(367,86),(373,320),(379,247),(383,356),(389,96),(397,260),(401,98),(409,383),(419,252),(421,315),(431,157),(433,150),(439,37),(443,410),(449,144),(457,45),(461,383),(463,406),(467,148),(479,290),(487,389),(491,404),(499,61),(503,57),(509,508),(521,424),(523,363),(541,421),(547,179),(557,58),(563,507),(569,112),(571,397),(577,111),(587,101),(593,348),(599,307),(601,30),(607,423),(613,175),(617,386),(619,255),(631,428),(641,489),(643,542),(647,408),(653,408),(659,239),(661,276),(673,256),(677,456),(683,31),(691,497),(701,366),(709,166),(719,612),(727,564),(733,478),(739,489),(743,151),(751,75),(757,433),(761,503),(769,631),(773,588),(787,311),(797,165),(809,392),(811,670),(821,459),(823,563),(827,234),(829,156),(839,487),(853,39),(857,49),(859,589),(863,503),(877,393),(881,313),(883,552),(887,492),(907,623),(911,138),(919,755),(929,323),(937,550),(941,700),(947,197),(953,227),(967,73),(971,506),(977,498),(983,679),(991,294),(997,889)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem rule7 : (rs7).all (ruleOK 1000000 30030 100000) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def rows7_0 : List Row := [
  ⟨121441,30,0,0⟩,
  ⟨126061,30,0,0⟩,
  ⟨102961,30,0,0⟩,
  ⟨109891,30,0,0⟩,
  ⟨112201,30,0,0⟩,
  ⟨114511,30,0,0⟩,
  ⟨116821,30,0,0⟩,
  ⟨126271,30,0,0⟩,
  ⟨128581,30,0,0⟩,
  ⟨100861,30,0,0⟩,
  ⟨103171,30,0,0⟩,
  ⟨107791,30,0,0⟩,
  ⟨112411,30,1,0x9c2c0007⟩,
  ⟨119341,30,0,0⟩,
  ⟨124171,30,0,0⟩,
  ⟨128791,30,0,0⟩,
  ⟨105691,30,0,0⟩,
  ⟨112621,30,0,0⟩,
  ⟨114931,30,0,0⟩,
  ⟨117241,30,0,0⟩,
  ⟨119551,30,0,0⟩,
  ⟨122281,30,0,0⟩,
  ⟨126901,30,0,0⟩,
  ⟨101491,30,0,0⟩
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem checked7_0 : CheckedRows 1000000 30030 100000 999999 xs7 rows7_0 :=
  checkedRows_sound (w := 30) xpos7 rule7 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def rows7_24 : List Row := [
  ⟨108421,30,0,0⟩,
  ⟨115351,30,0,0⟩,
  ⟨117661,30,0,0⟩,
  ⟨119971,30,0,0⟩,
  ⟨120517,30,0,0⟩,
  ⟨122827,30,0,0⟩,
  ⟨127447,30,0,0⟩,
  ⟨102037,30,0,0⟩,
  ⟨108967,30,0,0⟩,
  ⟨115897,30,0,0⟩,
  ⟨118207,30,0,0⟩,
  ⟨125347,30,0,0⟩,
  ⟨102247,30,0,0⟩,
  ⟨104557,30,0,0⟩,
  ⟨106867,30,0,0⟩,
  ⟨109177,30,0,0⟩,
  ⟨113797,30,0,0⟩,
  ⟨118417,30,0,0⟩,
  ⟨120937,30,0,0⟩,
  ⟨123247,30,0,0⟩,
  ⟨125557,30,0,0⟩,
  ⟨100147,30,0,0⟩,
  ⟨104767,30,0,0⟩,
  ⟨111697,30,0,0⟩
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem checked7_24 : CheckedRows 1000000 30030 100000 999999 xs7 rows7_24 :=
  checkedRows_sound (w := 30) xpos7 rule7 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def rows7_48 : List Row := [
  ⟨118627,30,0,0⟩,
  ⟨121357,30,0,0⟩,
  ⟨123667,30,0,0⟩,
  ⟨125977,30,0,0⟩,
  ⟨128287,30,0,0⟩,
  ⟨102877,30,0,0⟩,
  ⟨107497,30,0,0⟩,
  ⟨114427,30,0,0⟩,
  ⟨120433,30,0,0⟩,
  ⟨127363,30,0,0⟩,
  ⟨129673,29,0,0⟩,
  ⟨101953,30,0,0⟩,
  ⟨104263,30,0,0⟩,
  ⟨108883,30,0,0⟩,
  ⟨113503,30,0,0⟩,
  ⟨121903,30,0,0⟩,
  ⟨124213,30,0,0⟩,
  ⟨126523,30,0,0⟩,
  ⟨128833,30,0,0⟩,
  ⟨103423,30,0,0⟩,
  ⟨108043,30,0,0⟩,
  ⟨114973,30,0,0⟩,
  ⟨124423,30,0,0⟩,
  ⟨101323,30,0,0⟩
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem checked7_48 : CheckedRows 1000000 30030 100000 999999 xs7 rows7_48 :=
  checkedRows_sound (w := 30) xpos7 rule7 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def rows7_72 : List Row := [
  ⟨108253,30,0,0⟩,
  ⟨110563,30,0,0⟩,
  ⟨112873,30,0,0⟩,
  ⟨115183,30,0,0⟩,
  ⟨119803,30,0,0⟩,
  ⟨124633,30,0,0⟩,
  ⟨126943,30,0,0⟩,
  ⟨129253,29,0,0⟩,
  ⟨101533,30,0,0⟩,
  ⟨106153,30,0,0⟩,
  ⟨110773,30,0,0⟩,
  ⟨117703,30,0,0⟩,
  ⟨120979,30,0,0⟩,
  ⟨127909,30,0,0⟩,
  ⟨100189,30,0,0⟩,
  ⟨102499,30,0,0⟩,
  ⟨104809,30,0,0⟩,
  ⟨109429,30,0,0⟩,
  ⟨114049,30,0,0⟩,
  ⟨121189,30,0,0⟩,
  ⟨125809,30,0,0⟩,
  ⟨100399,30,0,0⟩,
  ⟨107329,30,0,0⟩,
  ⟨114259,30,0,0⟩
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem checked7_72 : CheckedRows 1000000 30030 100000 999999 xs7 rows7_72 :=
  checkedRows_sound (w := 30) xpos7 rule7 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def rows7_96 : List Row := [
  ⟨116569,30,0,0⟩,
  ⟨118879,30,0,0⟩,
  ⟨123709,30,0,0⟩,
  ⟨100609,30,0,0⟩,
  ⟨102919,30,0,0⟩,
  ⟨105229,30,0,0⟩,
  ⟨107539,30,0,0⟩,
  ⟨112159,30,0,0⟩,
  ⟨116779,30,0,0⟩,
  ⟨126439,30,0,0⟩,
  ⟨103339,30,0,0⟩,
  ⟨105649,30,0,0⟩,
  ⟨107959,30,0,0⟩,
  ⟨110269,30,0,0⟩,
  ⟨114889,30,0,0⟩,
  ⟨119509,30,0,0⟩
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem checked7_96 : CheckedRows 1000000 30030 100000 999999 xs7 rows7_96 :=
  checkedRows_sound (w := 30) xpos7 rule7 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def all7 : List Row := rows7_0 ++ rows7_24 ++ rows7_48 ++ rows7_72 ++ rows7_96
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cat7 : ∀ m, 100000 ≤ m → m ≤ 999999 → CatGap xs7 m := by
  apply catGap_width (d := 6) (by decide) (by decide) (by decide)
  apply bin_sound (M := 30030) (ps := [2, 3, 5, 7, 11, 13]) (rows := all7)
    (by decide) (by decide +kernel) xpos7 (by decide +kernel) (by decide +kernel)
  exact (checkedRows_append (checkedRows_append (checkedRows_append (checkedRows_append checked7_0 checked7_24) checked7_48) checked7_72) checked7_96)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def xs8 : List ℕ := [1, 3, 7, 73, 433, 607, 13381, 37279]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem xpos8 : ∀ x ∈ xs8, 0 < x := by simp [xs8]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def rs8 : List (ℕ × ℕ) := [(17,15),(19,2),(23,20),(29,2),(31,24),(37,29),(41,16),(43,35),(47,31),(53,5),(59,58),(61,17),(67,24),(71,47),(73,46),(79,8),(83,57),(89,77),(97,80),(101,49),(103,47),(107,26),(109,2),(113,4),(127,46),(131,93),(137,66),(139,116),(149,46),(151,143),(157,84),(163,133),(167,128),(173,12),(179,98),(181,147),(191,40),(193,47),(197,126),(199,178),(211,90),(223,110),(227,86),(229,133),(233,69),(239,202),(241,104),(251,198),(257,112),(263,137),(269,129),(271,85),(277,260),(281,243),(283,115),(293,234),(307,148),(311,227),(313,226),(317,179),(331,40),(337,82),(347,24),(349,240),(353,113),(359,151),(367,86),(373,320),(379,247),(383,356),(389,96),(397,260),(401,98),(409,383),(419,252),(421,315),(431,157),(433,150),(439,37),(443,410),(449,144),(457,45),(461,383),(463,406),(467,148),(479,290),(487,389),(491,404),(499,61),(503,57),(509,508),(521,424),(523,363),(541,421),(547,179),(557,58),(563,507),(569,112),(571,397),(577,111),(587,101),(593,348),(599,307),(601,30),(607,423),(613,175),(617,386),(619,255),(631,428),(641,489),(643,542),(647,408),(653,408),(659,239),(661,276),(673,256),(677,456),(683,31),(691,497),(701,366),(709,166),(719,612),(727,564),(733,478),(739,489),(743,151),(751,75),(757,433),(761,503),(769,631),(773,588),(787,311),(797,165),(809,392),(811,670),(821,459),(823,563),(827,234),(829,156),(839,487),(853,39),(857,49),(859,589),(863,503),(877,393),(881,313),(883,552),(887,492),(907,623),(911,138),(919,755),(929,323),(937,550),(941,700),(947,197),(953,227),(967,73),(971,506),(977,498),(983,679),(991,294),(997,889)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem rule8 : (rs8).all (ruleOK 10000000 30030 1000000) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def rows8_0 : List Row := [
  ⟨1024381,126,0,0⟩,
  ⟨1003591,127,0,0⟩,
  ⟨1005901,127,1,0x98e40069⟩,
  ⟨1010521,127,0,0⟩,
  ⟨1015141,127,0,0⟩,
  ⟨1017451,126,0,0⟩,
  ⟨1019761,126,1,0xb266000f⟩,
  ⟨1022491,126,0,0⟩,
  ⟨1027111,126,0,0⟩,
  ⟨1006321,127,0,0⟩,
  ⟨1008631,127,0,0⟩,
  ⟨1013251,127,1,0x135a00037⟩,
  ⟨1017871,126,0,0⟩,
  ⟨1020181,126,1,0x142680054⟩,
  ⟨1022701,126,0,0⟩,
  ⟨1025011,126,0,0⟩,
  ⟨1029631,126,0,0⟩,
  ⟨1004221,127,0,0⟩,
  ⟨1006531,127,0,0⟩,
  ⟨1008841,127,1,0x653e6002b⟩,
  ⟨1013461,127,0,0⟩,
  ⟨1022911,126,0,0⟩,
  ⟨1025221,126,1,0x146220026⟩,
  ⟨1029841,126,0,0⟩
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem checked8_0 : CheckedRows 10000000 30030 1000000 4800306 xs8 rows8_0 :=
  checkedRows_sound (w := 127) xpos8 rule8 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def rows8_24 : List Row := [
  ⟨1009051,127,0,0⟩,
  ⟨1011361,127,0,0⟩,
  ⟨1015981,127,0,0⟩,
  ⟨1020601,126,0,0⟩,
  ⟨1021147,126,0,0⟩,
  ⟨1023457,126,0,0⟩,
  ⟨1025767,126,0,0⟩,
  ⟨1000357,127,0,0⟩,
  ⟨1009597,127,0,0⟩,
  ⟨1011907,127,0,0⟩,
  ⟨1016527,126,0,0⟩,
  ⟨1023877,126,0,0⟩,
  ⟨1026187,126,0,0⟩,
  ⟨1028497,126,0,0⟩,
  ⟨1003087,127,0,0⟩,
  ⟨1012327,127,0,0⟩,
  ⟨1014637,127,0,0⟩,
  ⟨1019257,126,0,0⟩,
  ⟨1028707,126,0,0⟩,
  ⟨1000987,127,0,0⟩,
  ⟨1005607,127,0,0⟩,
  ⟨1010227,127,0,0⟩,
  ⟨1012537,127,1,0xc0e0006c⟩,
  ⟨1014847,127,0,0⟩
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem checked8_24 : CheckedRows 10000000 30030 1000000 4800306 xs8 rows8_24 :=
  checkedRows_sound (w := 127) xpos8 rule8 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def rows8_48 : List Row := [
  ⟨1019467,126,0,0⟩,
  ⟨1021987,126,0,0⟩,
  ⟨1026607,126,0,0⟩,
  ⟨1028917,126,0,0⟩,
  ⟨1001197,127,0,0⟩,
  ⟨1005817,127,0,0⟩,
  ⟨1015057,127,0,0⟩,
  ⟨1017367,126,0,0⟩,
  ⟨1021063,126,0,0⟩,
  ⟨1023373,126,0,0⟩,
  ⟨1027993,126,0,0⟩,
  ⟨1002583,127,0,0⟩,
  ⟨1004893,127,0,0⟩,
  ⟨1007203,127,0,0⟩,
  ⟨1011823,127,0,0⟩,
  ⟨1022533,126,0,0⟩,
  ⟨1027153,126,0,0⟩,
  ⟨1029463,126,0,0⟩,
  ⟨1001743,127,0,0⟩,
  ⟨1006363,127,0,0⟩,
  ⟨1015603,127,0,0⟩,
  ⟨1017913,126,0,0⟩,
  ⟨1025263,126,0,0⟩,
  ⟨1029883,126,0,0⟩
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem checked8_48 : CheckedRows 10000000 30030 1000000 4800306 xs8 rows8_48 :=
  checkedRows_sound (w := 127) xpos8 rule8 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def rows8_72 : List Row := [
  ⟨1002163,127,0,0⟩,
  ⟨1004473,127,0,0⟩,
  ⟨1009093,127,0,0⟩,
  ⟨1018333,126,0,0⟩,
  ⟨1020643,126,0,0⟩,
  ⟨1025473,126,0,0⟩,
  ⟨1004683,127,0,0⟩,
  ⟨1006993,127,0,0⟩,
  ⟨1011613,127,1,0x14cee006b⟩,
  ⟨1016233,127,0,0⟩,
  ⟨1018543,126,0,0⟩,
  ⟨1020853,126,0,0⟩,
  ⟨1021609,126,0,0⟩,
  ⟨1023919,126,0,0⟩,
  ⟨1028539,126,0,0⟩,
  ⟨1003129,127,0,0⟩,
  ⟨1005439,127,0,0⟩,
  ⟨1007749,127,1,0x14c6a003d⟩,
  ⟨1012369,127,1,0x28de40020⟩,
  ⟨1024339,126,0,0⟩,
  ⟨1026649,126,0,0⟩,
  ⟨1001239,127,0,0⟩,
  ⟨1005859,127,0,0⟩,
  ⟨1008169,127,0,0⟩
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem checked8_72 : CheckedRows 10000000 30030 1000000 4800306 xs8 rows8_72 :=
  checkedRows_sound (w := 127) xpos8 rule8 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def rows8_96 : List Row := [
  ⟨1010479,127,0,0⟩,
  ⟨1015099,127,0,0⟩,
  ⟨1022239,126,0,0⟩,
  ⟨1024549,126,0,0⟩,
  ⟨1026859,126,0,0⟩,
  ⟨1001449,127,0,0⟩,
  ⟨1010689,127,0,0⟩,
  ⟨1012999,127,0,0⟩,
  ⟨1017619,126,1,0x152680004⟩,
  ⟨1027069,126,0,0⟩,
  ⟨1029379,126,0,0⟩,
  ⟨1003969,127,0,0⟩,
  ⟨1008589,127,0,0⟩,
  ⟨1010899,127,0,0⟩,
  ⟨1013209,127,0,0⟩,
  ⟨1017829,126,0,0⟩
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem checked8_96 : CheckedRows 10000000 30030 1000000 4800306 xs8 rows8_96 :=
  checkedRows_sound (w := 127) xpos8 rule8 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def all8 : List Row := rows8_0 ++ rows8_24 ++ rows8_48 ++ rows8_72 ++ rows8_96
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cat8 : ∀ m, 1000000 ≤ m → m ≤ 4800306 → CatGap xs8 m := by
  apply catGap_width (d := 7) (by decide) (by decide) (by decide)
  apply bin_sound (M := 30030) (ps := [2, 3, 5, 7, 11, 13]) (rows := all8)
    (by decide) (by decide +kernel) xpos8 (by decide +kernel) (by decide +kernel)
  exact (checkedRows_append (checkedRows_append (checkedRows_append (checkedRows_append checked8_0 checked8_24) checked8_48) checked8_72) checked8_96)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def xs9 : List ℕ := [1, 3, 7, 73, 433, 607, 13381]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem xpos9 : ∀ x ∈ xs9, 0 < x := by simp [xs9]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def rs9 : List (ℕ × ℕ) := [(11,1),(13,7),(17,3),(19,1),(23,8),(29,25),(31,22),(37,3),(41,33),(43,17),(47,15),(53,26),(59,34),(61,52),(67,15),(71,47),(73,8),(79,38),(83,17),(89,64),(97,91),(101,38),(103,26),(107,80),(109,68),(113,7),(127,101),(131,68),(137,122),(139,47),(149,22),(151,64),(157,80),(163,111),(167,101),(173,159),(179,52),(181,25),(191,181),(193,159),(197,91),(199,181),(211,210),(223,120),(227,40),(229,12),(233,81),(239,206),(241,171),(251,202),(257,82),(263,129),(269,155),(271,231),(277,62),(281,186),(283,31),(293,60),(307,288),(311,117),(313,79),(317,237),(331,93),(337,268),(347,309),(349,118),(353,274),(359,53),(367,187),(373,254),(379,74),(383,352),(389,113),(397,259),(401,380),(409,372),(419,2),(421,419),(431,39),(433,233),(439,23),(443,154),(449,387),(457,37),(461,371),(463,183),(467,149),(479,276),(487,109),(491,325),(499,240),(503,103),(509,366),(521,196),(523,132),(541,152),(547,435),(557,496),(563,437),(569,84),(571,242),(577,294),(587,355),(593,545),(599,174),(601,83),(607,396),(613,505),(617,285),(619,563),(631,628),(641,58),(643,346),(647,114),(653,227),(659,568),(661,469),(673,266),(677,216),(683,335),(691,589),(701,464),(709,341),(719,517),(727,682),(733,185),(739,461),(743,46),(751,211),(757,602),(761,395),(769,260),(773,600),(787,401),(797,482),(809,235),(811,112),(821,778),(823,678),(827,382),(829,754),(839,4),(853,459),(857,151),(859,45),(863,300),(877,71),(881,709),(883,349),(887,283),(907,203),(911,603),(919,442),(929,668),(937,879),(941,354),(947,708),(953,59),(967,769),(971,504),(977,870),(983,763),(991,420),(997,508)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem rule9 : (rs9).all (ruleOK 100000 210 13382) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def rows9_0 : List Row := [
  ⟨13591,113,0,0⟩,
  ⟨13507,114,0,0⟩,
  ⟨13423,114,0,0⟩,
  ⟨13549,113,0,0⟩
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem checked9_0 : CheckedRows 100000 210 13382 37278 xs9 rows9_0 :=
  checkedRows_sound (w := 114) xpos9 rule9 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def all9 : List Row := rows9_0
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cat9 : ∀ m, 13382 ≤ m → m ≤ 37278 → CatGap xs9 m := by
  apply catGap_width (d := 5) (by decide) (by decide) (by decide)
  apply bin_sound (M := 210) (ps := [2, 3, 5, 7]) (rows := all9)
    (by decide) (by decide +kernel) xpos9 (by decide +kernel) (by decide +kernel)
  exact checked9_0
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def xs10 : List ℕ := [1, 3, 7, 73, 433, 607]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem xpos10 : ∀ x ∈ xs10, 0 < x := by simp [xs10]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def rs10 : List (ℕ × ℕ) := [(7,4),(11,7),(13,10),(17,4),(19,7),(23,10),(29,1),(31,30),(37,21),(41,26),(43,33),(47,11),(53,23),(59,2),(61,59),(67,38),(71,45),(73,56),(79,29),(83,36),(89,3),(97,55),(101,64),(103,79),(107,25),(109,40),(113,49),(127,72),(131,83),(137,32),(139,51),(149,5),(151,146),(157,89),(163,125),(167,39),(173,75),(179,6),(181,175),(191,121),(193,148),(197,46),(199,73),(211,204),(223,171),(227,53),(229,84),(233,101),(239,8),(241,233),(251,159),(257,60),(263,114),(269,9),(271,262),(277,157),(281,178),(283,217),(293,127),(307,174),(311,197),(313,240),(317,74),(331,320),(337,191),(347,81),(349,128),(353,153),(359,12),(367,208),(373,286),(379,139),(383,166),(389,13),(397,225),(401,254),(409,150),(419,14),(421,407),(431,273),(433,332),(439,161),(443,192),(449,15),(457,259),(461,292),(463,355),(467,109),(479,16),(487,276),(491,311),(499,183),(503,218),(509,17),(521,330),(523,401),(541,523),(547,310),(557,130),(563,244),(569,19),(571,552),(577,327),(587,137),(593,257),(599,20),(601,581),(607,344),(613,470),(617,144),(619,227),(631,610),(641,406),(643,493),(647,151),(653,283),(659,22),(661,639),(673,516),(677,158),(683,296),(691,668),(701,444),(709,260),(719,24),(727,412),(733,562),(739,271),(743,322),(751,726),(757,429),(761,482),(769,282),(773,335),(787,446),(797,186),(809,27),(811,784),(821,520),(823,631),(827,193),(829,304),(839,28),(853,654),(857,200),(859,315),(863,374),(877,497),(881,558),(883,677),(887,207),(907,514),(911,577),(919,337),(929,31),(937,531),(941,596),(947,221),(953,413),(967,548),(971,615),(977,228),(983,426),(991,958),(997,565)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem rule10 : (rs10).all (ruleOK 1000 30 608) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def rows10_0 : List Row := [
  ⟨631,13,0,0⟩,
  ⟨637,13,0,0⟩,
  ⟨613,13,0,0⟩,
  ⟨619,13,0,0⟩
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem checked10_0 : CheckedRows 1000 30 608 999 xs10 rows10_0 :=
  checkedRows_sound (w := 14) xpos10 rule10 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def all10 : List Row := rows10_0
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cat10 : ∀ m, 608 ≤ m → m ≤ 999 → CatGap xs10 m := by
  apply catGap_width (d := 3) (by decide) (by decide) (by decide)
  apply bin_sound (M := 30) (ps := [2, 3, 5]) (rows := all10)
    (by decide) (by decide +kernel) xpos10 (by decide +kernel) (by decide +kernel)
  exact checked10_0
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def xs11 : List ℕ := [1, 3, 7, 73, 433, 607]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem xpos11 : ∀ x ∈ xs11, 0 < x := by simp [xs11]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def rs11 : List (ℕ × ℕ) := [(11,1),(13,7),(17,3),(19,1),(23,8),(29,25),(31,22),(37,3),(41,33),(43,17),(47,15),(53,26),(59,34),(61,52),(67,15),(71,47),(73,8),(79,38),(83,17),(89,64),(97,91),(101,38),(103,26),(107,80),(109,68),(113,7),(127,101),(131,68),(137,122),(139,47),(149,22),(151,64),(157,80),(163,111),(167,101),(173,159),(179,52),(181,25),(191,181),(193,159),(197,91),(199,181),(211,210),(223,120),(227,40),(229,12),(233,81),(239,206),(241,171),(251,202),(257,82),(263,129),(269,155),(271,231),(277,62),(281,186),(283,31),(293,60),(307,288),(311,117),(313,79),(317,237),(331,93),(337,268),(347,309),(349,118),(353,274),(359,53),(367,187),(373,254),(379,74),(383,352),(389,113),(397,259),(401,380),(409,372),(419,2),(421,419),(431,39),(433,233),(439,23),(443,154),(449,387),(457,37),(461,371),(463,183),(467,149),(479,276),(487,109),(491,325),(499,240),(503,103),(509,366),(521,196),(523,132),(541,152),(547,435),(557,496),(563,437),(569,84),(571,242),(577,294),(587,355),(593,545),(599,174),(601,83),(607,396),(613,505),(617,285),(619,563),(631,628),(641,58),(643,346),(647,114),(653,227),(659,568),(661,469),(673,266),(677,216),(683,335),(691,589),(701,464),(709,341),(719,517),(727,682),(733,185),(739,461),(743,46),(751,211),(757,602),(761,395),(769,260),(773,600),(787,401),(797,482),(809,235),(811,112),(821,778),(823,678),(827,382),(829,754),(839,4),(853,459),(857,151),(859,45),(863,300),(877,71),(881,709),(883,349),(887,283),(907,203),(911,603),(919,442),(929,668),(937,879),(941,354),(947,708),(953,59),(967,769),(971,504),(977,870),(983,763),(991,420),(997,508)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem rule11 : (rs11).all (ruleOK 10000 210 1000) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def rows11_0 : List Row := [
  ⟨1111,43,0,0⟩,
  ⟨1021,43,0,0⟩,
  ⟨1147,43,0,0⟩,
  ⟨1027,43,0,0⟩,
  ⟨1063,43,0,0⟩,
  ⟨1153,43,0,0⟩,
  ⟨1069,43,0,0⟩,
  ⟨1189,42,0,0⟩
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem checked11_0 : CheckedRows 10000 210 1000 9999 xs11 rows11_0 :=
  checkedRows_sound (w := 43) xpos11 rule11 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def all11 : List Row := rows11_0
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cat11 : ∀ m, 1000 ≤ m → m ≤ 9999 → CatGap xs11 m := by
  apply catGap_width (d := 4) (by decide) (by decide) (by decide)
  apply bin_sound (M := 210) (ps := [2, 3, 5, 7]) (rows := all11)
    (by decide) (by decide +kernel) xpos11 (by decide +kernel) (by decide +kernel)
  exact checked11_0
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def xs12 : List ℕ := [1, 3, 7, 73, 433, 607]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem xpos12 : ∀ x ∈ xs12, 0 < x := by simp [xs12]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def rs12 : List (ℕ × ℕ) := [(11,1),(13,7),(17,3),(19,1),(23,8),(29,25),(31,22),(37,3),(41,33),(43,17),(47,15),(53,26),(59,34),(61,52),(67,15),(71,47),(73,8),(79,38),(83,17),(89,64),(97,91),(101,38),(103,26),(107,80),(109,68),(113,7),(127,101),(131,68),(137,122),(139,47),(149,22),(151,64),(157,80),(163,111),(167,101),(173,159),(179,52),(181,25),(191,181),(193,159),(197,91),(199,181),(211,210),(223,120),(227,40),(229,12),(233,81),(239,206),(241,171),(251,202),(257,82),(263,129),(269,155),(271,231),(277,62),(281,186),(283,31),(293,60),(307,288),(311,117),(313,79),(317,237),(331,93),(337,268),(347,309),(349,118),(353,274),(359,53),(367,187),(373,254),(379,74),(383,352),(389,113),(397,259),(401,380),(409,372),(419,2),(421,419),(431,39),(433,233),(439,23),(443,154),(449,387),(457,37),(461,371),(463,183),(467,149),(479,276),(487,109),(491,325),(499,240),(503,103),(509,366),(521,196),(523,132),(541,152),(547,435),(557,496),(563,437),(569,84),(571,242),(577,294),(587,355),(593,545),(599,174),(601,83),(607,396),(613,505),(617,285),(619,563),(631,628),(641,58),(643,346),(647,114),(653,227),(659,568),(661,469),(673,266),(677,216),(683,335),(691,589),(701,464),(709,341),(719,517),(727,682),(733,185),(739,461),(743,46),(751,211),(757,602),(761,395),(769,260),(773,600),(787,401),(797,482),(809,235),(811,112),(821,778),(823,678),(827,382),(829,754),(839,4),(853,459),(857,151),(859,45),(863,300),(877,71),(881,709),(883,349),(887,283),(907,203),(911,603),(919,442),(929,668),(937,879),(941,354),(947,708),(953,59),(967,769),(971,504),(977,870),(983,763),(991,420),(997,508)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem rule12 : (rs12).all (ruleOK 100000 210 10000) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def rows12_0 : List Row := [
  ⟨10081,16,0,0⟩,
  ⟨10021,16,0,0⟩,
  ⟨10147,16,0,0⟩,
  ⟨10207,16,0,0⟩,
  ⟨10123,16,0,0⟩,
  ⟨10063,16,0,0⟩,
  ⟨10189,16,0,0⟩,
  ⟨10039,16,0,0⟩
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem checked12_0 : CheckedRows 100000 210 10000 13380 xs12 rows12_0 :=
  checkedRows_sound (w := 17) xpos12 rule12 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def all12 : List Row := rows12_0
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cat12 : ∀ m, 10000 ≤ m → m ≤ 13380 → CatGap xs12 m := by
  apply catGap_width (d := 5) (by decide) (by decide) (by decide)
  apply bin_sound (M := 210) (ps := [2, 3, 5, 7]) (rows := all12)
    (by decide) (by decide +kernel) xpos12 (by decide +kernel) (by decide +kernel)
  exact checked12_0
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def xs13 : List ℕ := [1, 3, 7, 73, 433]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem xpos13 : ∀ x ∈ xs13, 0 < x := by simp [xs13]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def rs13 : List (ℕ × ℕ) := [(7,4),(11,7),(13,10),(17,4),(19,7),(23,10),(29,1),(31,30),(37,21),(41,26),(43,33),(47,11),(53,23),(59,2),(61,59),(67,38),(71,45),(73,56),(79,29),(83,36),(89,3),(97,55),(101,64),(103,79),(107,25),(109,40),(113,49),(127,72),(131,83),(137,32),(139,51),(149,5),(151,146),(157,89),(163,125),(167,39),(173,75),(179,6),(181,175),(191,121),(193,148),(197,46),(199,73),(211,204),(223,171),(227,53),(229,84),(233,101),(239,8),(241,233),(251,159),(257,60),(263,114),(269,9),(271,262),(277,157),(281,178),(283,217),(293,127),(307,174),(311,197),(313,240),(317,74),(331,320),(337,191),(347,81),(349,128),(353,153),(359,12),(367,208),(373,286),(379,139),(383,166),(389,13),(397,225),(401,254),(409,150),(419,14),(421,407),(431,273),(433,332),(439,161),(443,192),(449,15),(457,259),(461,292),(463,355),(467,109),(479,16),(487,276),(491,311),(499,183),(503,218),(509,17),(521,330),(523,401),(541,523),(547,310),(557,130),(563,244),(569,19),(571,552),(577,327),(587,137),(593,257),(599,20),(601,581),(607,344),(613,470),(617,144),(619,227),(631,610),(641,406),(643,493),(647,151),(653,283),(659,22),(661,639),(673,516),(677,158),(683,296),(691,668),(701,444),(709,260),(719,24),(727,412),(733,562),(739,271),(743,322),(751,726),(757,429),(761,482),(769,282),(773,335),(787,446),(797,186),(809,27),(811,784),(821,520),(823,631),(827,193),(829,304),(839,28),(853,654),(857,200),(859,315),(863,374),(877,497),(881,558),(883,677),(887,207),(907,514),(911,577),(919,337),(929,31),(937,531),(941,596),(947,221),(953,413),(967,548),(971,615),(977,228),(983,426),(991,958),(997,565)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem rule13 : (rs13).all (ruleOK 1000 30 434) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def rows13_0 : List Row := [
  ⟨451,6,0,0⟩,
  ⟨457,5,0,0⟩,
  ⟨463,5,0,0⟩,
  ⟨439,6,0,0⟩
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem checked13_0 : CheckedRows 1000 30 434 606 xs13 rows13_0 :=
  checkedRows_sound (w := 6) xpos13 rule13 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def all13 : List Row := rows13_0
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cat13 : ∀ m, 434 ≤ m → m ≤ 606 → CatGap xs13 m := by
  apply catGap_width (d := 3) (by decide) (by decide) (by decide)
  apply bin_sound (M := 30) (ps := [2, 3, 5]) (rows := all13)
    (by decide) (by decide +kernel) xpos13 (by decide +kernel) (by decide +kernel)
  exact checked13_0
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def xs14 : List ℕ := [1, 3, 7, 73]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem xpos14 : ∀ x ∈ xs14, 0 < x := by simp [xs14]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def rs14 : List (ℕ × ℕ) := [(7,4),(11,7),(13,10),(17,4),(19,7),(23,10),(29,1),(31,30),(37,21),(41,26),(43,33),(47,11),(53,23),(59,2),(61,59),(67,38),(71,45),(73,56),(79,29),(83,36),(89,3),(97,55),(101,64),(103,79),(107,25),(109,40),(113,49),(127,72),(131,83),(137,32),(139,51),(149,5),(151,146),(157,89),(163,125),(167,39),(173,75)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem rule14 : (rs14).all (ruleOK 100 30 74) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def rows14_0 : List Row := [
  ⟨91,1,0,0⟩,
  ⟨97,1,0,0⟩,
  ⟨79,1,0,0⟩
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem checked14_0 : CheckedRows 100 30 74 99 xs14 rows14_0 :=
  checkedRows_sound (w := 1) xpos14 rule14 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def all14 : List Row := rows14_0
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cat14 : ∀ m, 74 ≤ m → m ≤ 99 → CatGap xs14 m := by
  apply catGap_width (d := 2) (by decide) (by decide) (by decide)
  apply bin_sound (M := 30) (ps := [2, 3, 5]) (rows := all14)
    (by decide) (by decide +kernel) xpos14 (by decide +kernel) (by decide +kernel)
  exact checked14_0
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def xs15 : List ℕ := [1, 3, 7, 73]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem xpos15 : ∀ x ∈ xs15, 0 < x := by simp [xs15]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def rs15 : List (ℕ × ℕ) := [(7,4),(11,7),(13,10),(17,4),(19,7),(23,10),(29,1),(31,30),(37,21),(41,26),(43,33),(47,11),(53,23),(59,2),(61,59),(67,38),(71,45),(73,56),(79,29),(83,36),(89,3),(97,55),(101,64),(103,79),(107,25),(109,40),(113,49),(127,72),(131,83),(137,32),(139,51),(149,5),(151,146),(157,89),(163,125),(167,39),(173,75),(179,6),(181,175),(191,121),(193,148),(197,46),(199,73),(211,204),(223,171),(227,53),(229,84),(233,101),(239,8),(241,233),(251,159),(257,60),(263,114),(269,9),(271,262),(277,157),(281,178),(283,217),(293,127),(307,174),(311,197),(313,240),(317,74),(331,320),(337,191),(347,81),(349,128),(353,153),(359,12),(367,208),(373,286),(379,139),(383,166),(389,13),(397,225),(401,254),(409,150),(419,14),(421,407),(431,273),(433,332),(439,161),(443,192),(449,15),(457,259),(461,292),(463,355),(467,109),(479,16),(487,276),(491,311),(499,183),(503,218),(509,17),(521,330),(523,401),(541,523),(547,310),(557,130),(563,244),(569,19),(571,552),(577,327),(587,137),(593,257),(599,20),(601,581),(607,344),(613,470),(617,144),(619,227),(631,610),(641,406),(643,493),(647,151),(653,283),(659,22),(661,639),(673,516),(677,158),(683,296),(691,668),(701,444),(709,260),(719,24),(727,412),(733,562),(739,271),(743,322),(751,726),(757,429),(761,482),(769,282),(773,335),(787,446),(797,186),(809,27),(811,784),(821,520),(823,631),(827,193),(829,304),(839,28),(853,654),(857,200),(859,315),(863,374),(877,497),(881,558),(883,677),(887,207),(907,514),(911,577),(919,337),(929,31),(937,531),(941,596),(947,221),(953,413),(967,548),(971,615),(977,228),(983,426),(991,958),(997,565)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem rule15 : (rs15).all (ruleOK 1000 30 100) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def rows15_0 : List Row := [
  ⟨121,11,0,0⟩,
  ⟨127,11,0,0⟩,
  ⟨103,11,0,0⟩,
  ⟨109,11,0,0⟩
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem checked15_0 : CheckedRows 1000 30 100 432 xs15 rows15_0 :=
  checkedRows_sound (w := 12) xpos15 rule15 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def all15 : List Row := rows15_0
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cat15 : ∀ m, 100 ≤ m → m ≤ 432 → CatGap xs15 m := by
  apply catGap_width (d := 3) (by decide) (by decide) (by decide)
  apply bin_sound (M := 30) (ps := [2, 3, 5]) (rows := all15)
    (by decide) (by decide +kernel) xpos15 (by decide +kernel) (by decide +kernel)
  exact checked15_0
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def xs16 : List ℕ := [1, 3, 7]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem xpos16 : ∀ x ∈ xs16, 0 < x := by simp [xs16]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def rs16 : List (ℕ × ℕ) := [(7,4),(11,7),(13,10),(17,4)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem rule16 : (rs16).all (ruleOK 10 30 8) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def all16 : List Row := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cat16 : ∀ m, 8 ≤ m → m ≤ 9 → CatGap xs16 m := by
  apply catGap_width (d := 1) (by decide) (by decide) (by decide)
  apply bin_sound (M := 30) (ps := [2, 3, 5]) (rows := all16)
    (by decide) (by decide +kernel) xpos16 (by decide +kernel) (by decide +kernel)
  simp [CheckedRows,all16]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def xs17 : List ℕ := [1, 3, 7]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem xpos17 : ∀ x ∈ xs17, 0 < x := by simp [xs17]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def rs17 : List (ℕ × ℕ) := [(7,4),(11,7),(13,10),(17,4),(19,7),(23,10),(29,1),(31,30),(37,21),(41,26),(43,33),(47,11),(53,23),(59,2),(61,59),(67,38),(71,45),(73,56),(79,29),(83,36),(89,3),(97,55),(101,64),(103,79),(107,25),(109,40)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem rule17 : (rs17).all (ruleOK 100 30 10) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def rows17_0 : List Row := [
  ⟨31,2,0,0⟩,
  ⟨37,2,0,0⟩,
  ⟨13,2,0,0⟩,
  ⟨19,2,0,0⟩
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem checked17_0 : CheckedRows 100 30 10 72 xs17 rows17_0 :=
  checkedRows_sound (w := 3) xpos17 rule17 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def all17 : List Row := rows17_0
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cat17 : ∀ m, 10 ≤ m → m ≤ 72 → CatGap xs17 m := by
  apply catGap_width (d := 2) (by decide) (by decide) (by decide)
  apply bin_sound (M := 30) (ps := [2, 3, 5]) (rows := all17)
    (by decide) (by decide +kernel) xpos17 (by decide +kernel) (by decide +kernel)
  exact checked17_0
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def xs18 : List ℕ := [1, 3]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem xpos18 : ∀ x ∈ xs18, 0 < x := by simp [xs18]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def rs18 : List (ℕ × ℕ) := [(7,4),(11,7),(13,10)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem rule18 : (rs18).all (ruleOK 10 30 4) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def all18 : List Row := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cat18 : ∀ m, 4 ≤ m → m ≤ 6 → CatGap xs18 m := by
  apply catGap_width (d := 1) (by decide) (by decide) (by decide)
  apply bin_sound (M := 30) (ps := [2, 3, 5]) (rows := all18)
    (by decide) (by decide +kernel) xpos18 (by decide +kernel) (by decide +kernel)
  simp [CheckedRows,all18]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def xs19 : List ℕ := [1]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem xpos19 : ∀ x ∈ xs19, 0 < x := by simp [xs19]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def rs19 : List (ℕ × ℕ) := [(7,4),(11,7)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem rule19 : (rs19).all (ruleOK 10 30 2) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private def all19 : List Row := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem cat19 : ∀ m, 2 ≤ m → m ≤ 2 → CatGap xs19 m := by
  apply catGap_width (d := 1) (by decide) (by decide) (by decide)
  apply bin_sound (M := 30) (ps := [2, 3, 5]) (rows := all19)
    (by decide) (by decide +kernel) xpos19 (by decide +kernel) (by decide +kernel)
  simp [CheckedRows,all19]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem transition1 (m : ℕ) (hl : 1 < m) (hh : m < 3) :
    CatGap [1] m := by
  exact cat19 m (by omega) (by omega)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem transition2 (m : ℕ) (hl : 3 < m) (hh : m < 7) :
    CatGap [1, 3] m := by
  exact cat18 m (by omega) (by omega)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem transition3 (m : ℕ) (hl : 7 < m) (hh : m < 73) :
    CatGap [1, 3, 7] m := by
  by_cases cut0 : m ≤ 9
  · exact cat16 m (by omega) cut0
  exact cat17 m (by omega) (by omega)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem transition4 (m : ℕ) (hl : 73 < m) (hh : m < 433) :
    CatGap [1, 3, 7, 73] m := by
  by_cases cut0 : m ≤ 99
  · exact cat14 m (by omega) cut0
  exact cat15 m (by omega) (by omega)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem transition5 (m : ℕ) (hl : 433 < m) (hh : m < 607) :
    CatGap [1, 3, 7, 73, 433] m := by
  exact cat13 m (by omega) (by omega)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem transition6 (m : ℕ) (hl : 607 < m) (hh : m < 13381) :
    CatGap [1, 3, 7, 73, 433, 607] m := by
  by_cases cut0 : m ≤ 999
  · exact cat10 m (by omega) cut0
  by_cases cut1 : m ≤ 9999
  · exact cat11 m (by omega) cut1
  exact cat12 m (by omega) (by omega)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem transition7 (m : ℕ) (hl : 13381 < m) (hh : m < 37279) :
    CatGap [1, 3, 7, 73, 433, 607, 13381] m := by
  exact cat9 m (by omega) (by omega)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem transition8 (m : ℕ) (hl : 37279 < m) (hh : m < 4800307) :
    CatGap [1, 3, 7, 73, 433, 607, 13381, 37279] m := by
  by_cases cut0 : m ≤ 99999
  · exact cat6 m (by omega) cut0
  by_cases cut1 : m ≤ 999999
  · exact cat7 m (by omega) cut1
  exact cat8 m (by omega) (by omega)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem transition9 (m : ℕ) (hl : 4800307 < m) (hh : m < 1281054613) :
    CatGap [1, 3, 7, 73, 433, 607, 13381, 37279, 4800307] m := by
  by_cases cut0 : m ≤ 9999999
  · exact cat2 m (by omega) cut0
  by_cases cut1 : m ≤ 99999999
  · exact cat3 m (by omega) cut1
  by_cases cut2 : m ≤ 999999999
  · exact cat4 m (by omega) cut2
  exact cat5 m (by omega) (by omega)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem transition10 (m : ℕ) (hl : 1281054613 < m) (hh : m < 63338216281) :
    CatGap [1, 3, 7, 73, 433, 607, 13381, 37279, 4800307, 1281054613] m := by
  by_cases cut0 : m ≤ 9999999999
  · exact cat0 m (by omega) cut0
  exact cat1 m (by omega) (by omega)
end A088647Mask

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem OMA.solution : OMA.R_oeis_a088647_R1.H1 := by
  intro j
  fin_cases j
  · exact A088647Mask.transition1
  · exact A088647Mask.transition2
  · exact A088647Mask.transition3
  · exact A088647Mask.transition4
  · exact A088647Mask.transition5
  · exact A088647Mask.transition6
  · exact A088647Mask.transition7
  · exact A088647Mask.transition8
  · exact A088647Mask.transition9
  · exact A088647Mask.transition10
