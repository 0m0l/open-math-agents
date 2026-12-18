import OMAReductions.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1

/-! The periodic-column lemma is from the merged ancestor. The digit-division and
xor certificate verifier follow the immediate parent reduction (PR 17944).
This reduction computes new certificates for column 21. -/
namespace OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1
open OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1
private theorem weight_half (n : ℕ) :
    (Nat.digits 2 n).count 1 = (Nat.digits 2 (n/2)).count 1 + n%2 := by
  have hh := count_ones_append (n/2) 1 (n%2) (by simpa using Nat.mod_lt n (by decide : 0 < 2))
  rw [pow_one, Nat.div_add_mod'] at hh
  change (Nat.digits 2 n).count 1 = (Nat.digits 2 (n / 2)).count 1 + (Nat.digits 2 (n % 2)).count 1 at hh
  rw [hh]
  have h : n%2 = 0 ∨ n%2 = 1 := by omega
  rcases h with h | h <;> rw [h] <;> rfl

private theorem xor_weight (a b : ℕ) : (Nat.digits 2 (a ^^^ b)).count 1 % 2 = ((Nat.digits 2 a).count 1 + (Nat.digits 2 b).count 1) % 2 := by
  induction h : a+b using Nat.strong_induction_on generalizing a b with
  | h n ih =>
    by_cases hzero : n = 0
    · have ha : a = 0 := by omega
      have hb : b = 0 := by omega
      subst a; subst b; rfl
    have half := ih (a/2+b/2) (by omega) (a/2) (b/2) rfl
    have ha := weight_half a
    have hb := weight_half b
    have hab := weight_half (a ^^^ b)
    rw [Nat.xor_div_two] at hab
    have hmod := Nat.xor_mod_two_eq (m := a) (n := b)
    omega

/-- Folding the two halves with xor preserves the parity and halves the bit width. -/
private lemma extend_pow_mod {n r d m s : ℕ} (b : ℕ) (h : 2^n ≡ r [MOD d])
    (hm : n+n+b = m) (hs : (r*r*2^b)%d = s) : 2^m ≡ s [MOD d] := by
  subst m s
  rw [pow_add, pow_add]
  exact ((h.mul h).mul (Nat.ModEq.refl _)).trans (Nat.mod_modEq _ _).symm


set_option maxHeartbeats 3000000 in
private theorem verify_word_table (ds : List (Bool × ℕ)) (w t d : ℕ) (hd : 0 < d)
    (hc : ∀ s ∈ ds, s.2 < 2^t) (trace : List ℕ) :
    let cap := 4194304
    let fill (b : Bool) (j : ℕ) : ℕ := if b then 2^j-1 else 0
    let fold := Nat.rec (motive := fun _ => ℕ → ℕ) (fun v => (Nat.digits 2 v).count 1 % 2)
      (fun j f v => let base := 2^(8 * 2^j); f ((v / base) ^^^ (v % base)))
    let step (st : ℕ) (s : ℕ × ℕ) :=
      let v := ((st/2) <<< s.1) + s.2
      2*(v % d) + ((st % 2 + fold 19 (v / d)) % 2)
    let bits (s : Bool × ℕ) : List (ℕ × ℕ) :=
      List.replicate (w/cap) (cap, fill s.1 cap) ++ [(w%cap, fill s.1 (w%cap)),(t,s.2)]
    let chunks := ds.reverse.flatMap bits
    chunks.length = trace.length →
      ((chunks.zip trace).foldr (fun r f i => (step i r.1 == r.2) && f r.2)
        (fun i => i%2 == 0) 0) = true →
      (Nat.digits 2 (ds.foldr (fun s v => (((v <<< w) + fill s.1 w) <<< t) + s.2) 0 / d)).count 1 % 2 = 0 := by
  intro cap fill fold step bits chunks hlen cert
  let ones (x : ℕ) := (Nat.digits 2 x).count 1
  let good (st n : ℕ) : Prop := st/2 = n % d ∧ st%2 = ones (n / d) % 2
  have fold_ok (j v : ℕ) : fold j v = ones v % 2 := by
    induction j generalizing v with
    | zero => rfl
    | succ j ih =>
      let width := 8*2^j
      change fold j ((v / 2^width) ^^^ (v % 2^width)) = _
      rw [ih,show ones ((v / 2^width) ^^^ (v % 2^width))%2 = (ones (v/2^width) + ones (v%2^width))%2 from xor_weight _ _]
      have h := count_ones_append (v/2^width) width (v%2^width) (Nat.mod_lt _ (by positivity))
      rw [Nat.div_add_mod'] at h
      exact congrArg (· % 2) h.symm
  have step_ok (st : ℕ) (n j c : ℕ) (hs : good st n) (hlt : c < 2^j) :
      good (step st (j,c)) ((n <<< j) + c) := by
    obtain ⟨hrem,hpar⟩ := hs
    have he : n*2^j+c = (n%d * 2^j+c) + (n/d * 2^j)*d := by
      calc
        n*2^j+c = (n%d+d*(n/d))*2^j+c := by rw [Nat.mod_add_div]
        _ = _ := by ring
    have hv : (n%d * 2^j+c)/d < 2^j := by
      apply (Nat.div_lt_iff_lt_mul hd).mpr
      have h := Nat.mul_le_mul_right (2^j) (Nat.succ_le_of_lt (Nat.mod_lt n hd))
      rw [Nat.succ_mul] at h
      nlinarith only [h,hlt]
    change (2*((((st/2) <<< j) + c)%d) + ((st%2 + fold 19 ((((st/2) <<< j) + c)/d))%2))/2 = _ ∧
      (2*((((st/2) <<< j) + c)%d) + ((st%2 + fold 19 ((((st/2) <<< j) + c)/d))%2))%2 = _
    simp only [Nat.shiftLeft_eq,hrem,he,Nat.add_mul_mod_self_right, Nat.add_mul_div_right _ _ hd]
    rw [Nat.add_comm ((n%d*2^j+c)/d), show ones ((n/d)*2^j+(n%d*2^j+c)/d) =
      ones (n/d) + ones ((n%d*2^j+c)/d) from count_ones_append _ _ _ hv]
    rw [fold_ok]
    omega
  have fill_lt (b : Bool) (i : ℕ) : fill b i < 2^i := by
    have h := Nat.two_pow_pos i
    cases b <;> simp [fill]
  have join (n i j : ℕ) (b : Bool) :
      (((n <<< i) + fill b i) <<< j) + fill b j = (n <<< (i+j)) + fill b (i+j) := by
    simp only [Nat.shiftLeft_eq, pow_add]
    cases b
    · simp [fill, mul_assoc]
    · simp only [fill,if_true,pow_add]
      have hi := Nat.two_pow_pos i
      have hj := Nat.two_pow_pos j
      rw [Nat.add_mul]
      have e := congrArg (fun z : ℕ => z * 2^j) (Nat.sub_add_cancel (show 1 ≤ 2^i by omega))
      simp only [Nat.add_mul, Nat.one_mul] at e
      rw [Nat.mul_assoc]
      omega
  have reps (st n : ℕ) (b : Bool) (m : ℕ) (hs : good st n) :
      good ((List.replicate m (cap,fill b cap)).foldl step st)
        ((n <<< (cap*m)) + fill b (cap*m)) := by
    induction m with
    | zero => simpa [fill] using hs
    | succ m ih =>
      rw [List.replicate_succ',List.foldl_append,List.foldl_cons,List.foldl_nil]
      have h := step_ok _ _ cap _ ih (fill_lt b cap)
      rw [join, ← Nat.mul_succ] at h
      exact h
  have ds_ok (xs : List (Bool × ℕ)) (hh : ∀ s ∈ xs, s.2 < 2^t) :
      good ((xs.reverse.flatMap bits).foldl step 0)
        (xs.foldr (fun s v => (((v <<< w) + fill s.1 w) <<< t) + s.2) 0) := by
    induction xs with
    | nil => simp [good,ones]
    | cons s xs ih =>
      have h := step_ok _ _ _ _ (reps _ _ s.1 (w/cap) (ih (fun x hx => hh x (by simp [hx])))) (fill_lt s.1 (w%cap))
      rw [join, Nat.add_comm (cap*(w/cap)), Nat.mod_add_div] at h
      simpa only [List.reverse_cons,List.flatMap_append,List.flatMap_singleton,bits,List.foldl_append,
        List.foldl_cons,List.foldl_nil,List.foldr_cons] using step_ok _ _ _ _ h (hh s (by simp))
  have valid (xs : List (ℕ × ℕ)) (ys : List ℕ) (i : ℕ) (he : xs.length = ys.length)
      (hv : ((xs.zip ys).foldr (fun r f i => (step i r.1 == r.2) && f r.2)
        (fun i => i%2 == 0) i) = true) : xs.foldl step i % 2 = 0 := by
    induction xs generalizing ys i with
    | nil => simpa using hv
    | cons x xs ih =>
      cases ys with
      | nil => simp at he
      | cons y ys =>
        simp only [List.zip_cons_cons,List.foldr_cons,Bool.and_eq_true,beq_iff_eq] at hv
        rw [List.foldl_cons,hv.1]
        exact ih ys y (Nat.succ.inj he) hv.2
  exact (ds_ok ds hc).2.symm.trans (valid chunks trace 0 hlen cert)



private theorem foldr_cast (x B : ℕ) (hx : 0 < x) (ds : List (Bool × ℕ)) :
    ((ds.foldr (fun s v => (v * x + (if s.1 then x - 1 else 0)) * B + s.2) 0 : ℕ) : ℤ) =
      ds.foldr
        (fun s (v : ℤ) => (v * (x : ℤ) + (if s.1 then (x : ℤ) - 1 else 0)) * (B : ℤ) + s.2) 0 := by
  induction ds with
  | nil => rfl
  | cons d ds hd =>
    cases d with
    | mk b c =>
      cases b <;> simp [List.foldr, hd, Nat.cast_sub (show 1 ≤ x by omega)]

private theorem descending_cast (n k : ℕ) (hkn : k ≤ n) :
    ((n.descFactorial k : ℕ) : ℤ) = ∏ i ∈ Finset.range k, ((n : ℤ) - (i : ℤ)) := by
  rw [Nat.descFactorial_eq_prod_range, Nat.cast_prod]
  apply Finset.prod_congr rfl
  intro i hi
  exact Nat.cast_sub ((Finset.mem_range.mp hi).le.trans hkn)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
private theorem falling21 (x B : ℕ) (hx : 0 < x) (hB : B = 36893488147419103232) :
    ([(false, 0), (false, 2432902008176640000), (true, 28140540110657503232), (false, 13803759753640703999), (true, 24022556902268114432), (false, 8037811822645051775), (true, 33293508629471496032), (false, 1206647803780373359), (true, 36582154504257712592), (false, 63030812099294895), (true, 36883345847553591782), (false, 1307535010540394), (true, 36893352562236203702), (false, 11310276995380), (true, 36893487391307918732), (false, 40171771629), (true, 36893488145746822412), (false, 53327945), (true, 36893488147417846382), (false, 20614), (true, 36893488147419103022), (false, 0)] : List (Bool × ℕ)).foldr
      (fun s v => (v * x + (if s.1 then x - 1 else 0)) * B + s.2) 0 =
        (x * B).descFactorial 21 := by
  have hlarge : 21 ≤ x * B := by
    rw [hB]
    have hp := Nat.mul_le_mul_right 36893488147419103232 (show 1 ≤ x by omega)
    omega
  apply Int.ofNat_inj.mp
  rw [foldr_cast x B hx, descending_cast _ _ hlarge, hB]
  norm_num only [List.foldr_cons, List.foldr_nil, Prod.fst, Prod.snd, if_true, if_false,
    Bool.false_eq_true, Finset.prod_range_succ, Finset.prod_range_zero, Nat.cast_mul, Nat.cast_ofNat]
  ring

private theorem word21 (w : ℕ) :
    ([(false, 0), (false, 2432902008176640000), (true, 28140540110657503232), (false, 13803759753640703999), (true, 24022556902268114432), (false, 8037811822645051775), (true, 33293508629471496032), (false, 1206647803780373359), (true, 36582154504257712592), (false, 63030812099294895), (true, 36883345847553591782), (false, 1307535010540394), (true, 36893352562236203702), (false, 11310276995380), (true, 36893487391307918732), (false, 40171771629), (true, 36893488145746822412), (false, 53327945), (true, 36893488147417846382), (false, 20614), (true, 36893488147419103022), (false, 0)] : List (Bool × ℕ)).foldr
      (fun s v => (((v <<< w) + (if s.1 then (2 ^ w) - 1 else 0)) <<< 65) + s.2) 0 =
        (2 ^ (w + 65)).descFactorial 21 := by
  rw [pow_add]
  simpa only [Nat.shiftLeft_eq] using falling21 (2 ^ w) (2 ^ 65) (Nat.two_pow_pos _) rfl

set_option maxHeartbeats 3000000 in
private theorem certify21 (w : ℕ) (trace : List ℕ) :
    let ds : List (Bool × ℕ) := [(false, 0), (false, 2432902008176640000), (true, 28140540110657503232), (false, 13803759753640703999), (true, 24022556902268114432), (false, 8037811822645051775), (true, 33293508629471496032), (false, 1206647803780373359), (true, 36582154504257712592), (false, 63030812099294895), (true, 36883345847553591782), (false, 1307535010540394), (true, 36893352562236203702), (false, 11310276995380), (true, 36893487391307918732), (false, 40171771629), (true, 36893488145746822412), (false, 53327945), (true, 36893488147417846382), (false, 20614), (true, 36893488147419103022), (false, 0)]
    let d : ℕ := 194896477400625
    let t : ℕ := 65
    let cap := 4194304
    let fill (b : Bool) (j : ℕ) : ℕ := if b then 2 ^ j - 1 else 0
    let fold := Nat.rec (motive := fun _ => ℕ → ℕ) (fun v => (Nat.digits 2 v).count 1 % 2)
      (fun j f v => let base := 2^(8 * 2^j); f ((v / base) ^^^ (v % base)))
    let step (st : ℕ) (s : ℕ × ℕ) :=
      let v := ((st / 2) <<< s.1) + s.2
      2 * (v % d) + ((st % 2 + fold 19 (v / d)) % 2)
    let parts (s : Bool × ℕ) : List (ℕ × ℕ) :=
      List.replicate (w / cap) (cap, fill s.1 cap) ++ [(w % cap, fill s.1 (w % cap)), (t, s.2)]
    let chunks := ds.reverse.flatMap parts
    chunks.length = trace.length →
      ((chunks.zip trace).foldr (fun r f i => (step i r.1 == r.2) && f r.2)
        (fun i => i % 2 == 0) 0) = true →
      (Nat.digits 2 ((2 ^ (w + t)).descFactorial 21 / d)).count 1 % 2 = 0 := by
  intro ds d t cap fill fold step parts chunks hlen cert
  have hc : ∀ s ∈ ds, s.2 < 2 ^ t := by dsimp only [ds, t]; decide
  have h := verify_word_table ds w t d (by decide) hc trace
  rw [← word21 w]
  exact h hlen cert

private theorem modular_order21 : (2 : ℕ) ^ 321489000 % 194896477400625 = 1 % 194896477400625 := by
  have h0 : (2 : ℕ) ^ 0 ≡ 1 [MOD 194896477400625] := by decide

  have h1 : (2 : ℕ) ^ 1 ≡ 2 [MOD 194896477400625] :=
    extend_pow_mod 1 h0 (by decide) (by decide)
  have h2 : (2 : ℕ) ^ 2 ≡ 4 [MOD 194896477400625] :=
    extend_pow_mod 0 h1 (by decide) (by decide)
  have h4 : (2 : ℕ) ^ 4 ≡ 16 [MOD 194896477400625] :=
    extend_pow_mod 0 h2 (by decide) (by decide)
  have h9 : (2 : ℕ) ^ 9 ≡ 512 [MOD 194896477400625] :=
    extend_pow_mod 1 h4 (by decide) (by decide)
  have h19 : (2 : ℕ) ^ 19 ≡ 524288 [MOD 194896477400625] :=
    extend_pow_mod 1 h9 (by decide) (by decide)
  have h38 : (2 : ℕ) ^ 38 ≡ 274877906944 [MOD 194896477400625] :=
    extend_pow_mod 0 h19 (by decide) (by decide)
  have h76 : (2 : ℕ) ^ 76 ≡ 168219080945386 [MOD 194896477400625] :=
    extend_pow_mod 0 h38 (by decide) (by decide)
  have h153 : (2 : ℕ) ^ 153 ≡ 105260737835492 [MOD 194896477400625] :=
    extend_pow_mod 1 h76 (by decide) (by decide)
  have h306 : (2 : ℕ) ^ 306 ≡ 134783495847064 [MOD 194896477400625] :=
    extend_pow_mod 0 h153 (by decide) (by decide)
  have h613 : (2 : ℕ) ^ 613 ≡ 3368542810817 [MOD 194896477400625] :=
    extend_pow_mod 1 h306 (by decide) (by decide)
  have h1226 : (2 : ℕ) ^ 1226 ≡ 49596330575614 [MOD 194896477400625] :=
    extend_pow_mod 0 h613 (by decide) (by decide)
  have h2452 : (2 : ℕ) ^ 2452 ≡ 20462013665746 [MOD 194896477400625] :=
    extend_pow_mod 0 h1226 (by decide) (by decide)
  have h4905 : (2 : ℕ) ^ 4905 ≡ 115658740263032 [MOD 194896477400625] :=
    extend_pow_mod 1 h2452 (by decide) (by decide)
  have h9811 : (2 : ℕ) ^ 9811 ≡ 145749962096048 [MOD 194896477400625] :=
    extend_pow_mod 1 h4905 (by decide) (by decide)
  have h19622 : (2 : ℕ) ^ 19622 ≡ 42226353719554 [MOD 194896477400625] :=
    extend_pow_mod 0 h9811 (by decide) (by decide)
  have h39244 : (2 : ℕ) ^ 39244 ≡ 163962929280166 [MOD 194896477400625] :=
    extend_pow_mod 0 h19622 (by decide) (by decide)
  have h78488 : (2 : ℕ) ^ 78488 ≡ 127945409892556 [MOD 194896477400625] :=
    extend_pow_mod 0 h39244 (by decide) (by decide)
  have h156977 : (2 : ℕ) ^ 156977 ≡ 84852451765022 [MOD 194896477400625] :=
    extend_pow_mod 1 h78488 (by decide) (by decide)
  have h313954 : (2 : ℕ) ^ 313954 ≡ 104503647004234 [MOD 194896477400625] :=
    extend_pow_mod 0 h156977 (by decide) (by decide)
  have h627908 : (2 : ℕ) ^ 627908 ≡ 72717070301131 [MOD 194896477400625] :=
    extend_pow_mod 0 h313954 (by decide) (by decide)
  have h1255816 : (2 : ℕ) ^ 1255816 ≡ 100889117644786 [MOD 194896477400625] :=
    extend_pow_mod 0 h627908 (by decide) (by decide)
  have h2511632 : (2 : ℕ) ^ 2511632 ≡ 25391338273921 [MOD 194896477400625] :=
    extend_pow_mod 0 h1255816 (by decide) (by decide)
  have h5023265 : (2 : ℕ) ^ 5023265 ≡ 160044683874107 [MOD 194896477400625] :=
    extend_pow_mod 1 h2511632 (by decide) (by decide)
  have h10046531 : (2 : ℕ) ^ 10046531 ≡ 86251607669273 [MOD 194896477400625] :=
    extend_pow_mod 1 h5023265 (by decide) (by decide)
  have h20093062 : (2 : ℕ) ^ 20093062 ≡ 60952880403529 [MOD 194896477400625] :=
    extend_pow_mod 0 h10046531 (by decide) (by decide)
  have h40186125 : (2 : ℕ) ^ 40186125 ≡ 110505277848932 [MOD 194896477400625] :=
    extend_pow_mod 1 h20093062 (by decide) (by decide)
  have h80372250 : (2 : ℕ) ^ 80372250 ≡ 63866781948124 [MOD 194896477400625] :=
    extend_pow_mod 0 h40186125 (by decide) (by decide)
  have h160744500 : (2 : ℕ) ^ 160744500 ≡ 68786992023751 [MOD 194896477400625] :=
    extend_pow_mod 0 h80372250 (by decide) (by decide)
  have h321489000 : (2 : ℕ) ^ 321489000 ≡ 1 [MOD 194896477400625] :=
    extend_pow_mod 0 h160744500 (by decide) (by decide)
  exact h321489000


set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem parity21_0 :
    (Nat.digits 2 ((2 ^ 3016985).descFactorial 21 / 194896477400625)).count 1 % 2 = 0 := by
  let trace : List ℕ := [0, 0, 95984630141401, 99943700055844, 235691030074144, 84961804257137, 267016069499987,
    254922769193767, 80460122034966, 232830727994752, 4783629015052, 245084824340389, 173436167610739, 358864271238475,
    28966108344174, 286472384026583, 112828592355232, 364896366339335, 103543589854535, 299951646416292, 345832808643192,
    112797681463583, 68967911779883, 276046461160939, 239029526556288, 262663193727607, 361115141671957, 246993323586977,
    35871438312677, 83849974035551, 137290615189451, 96653207749464, 135983334635514, 196499999888549, 377649751171049,
    191831503749750, 248973845256000, 239788847339998, 102042464816249, 352669816248750, 352669816248750, 0,
    0, 0]
  rw [show 3016985 = 3016920 + 65 by decide]
  apply certify21 3016920 trace
  · dsimp only [trace]; decide +kernel
  · dsimp only [trace]; decide +kernel


private theorem column21 (a : ℕ) (ha : 65 ≤ a) :
    OeisA249609.isEvil ((2 ^ a).choose 21) = true ↔
      (Nat.digits 2 ((2 ^ ((a - 65) % 642978000 + 65)).descFactorial 21 / 194896477400625)).count 1 % 2 = 0 := by
  exact periodic_column (a := a) (k := 21) (t := 65) (d := 194896477400625)
    (z := 18) (l := 321489000) (ds := [(false, 0), (false, 2432902008176640000), (true, 28140540110657503232), (false, 13803759753640703999), (true, 24022556902268114432), (false, 8037811822645051775), (true, 33293508629471496032), (false, 1206647803780373359), (true, 36582154504257712592), (false, 63030812099294895), (true, 36883345847553591782), (false, 1307535010540394), (true, 36893352562236203702), (false, 11310276995380), (true, 36893487391307918732), (false, 40171771629), (true, 36893488145746822412), (false, 53327945), (true, 36893488147417846382), (false, 20614), (true, 36893488147419103022), (false, 0)])
    ha (by decide) modular_order21 (by decide) (by
      intro w
      rw [pow_add]
      exact falling21 (2 ^ w) (2 ^ 65) (Nat.two_pow_pos _) rfl) (by decide)

private theorem haveWitness (t i e : ℕ) (ht : t % 90 = 8) (hi : t / 90 % 21 = i)
    (he : e = 3016985 + 30618000 * i)
    (hc : (Nat.digits 2 ((2 ^ e).descFactorial 21 / 194896477400625)).count 1 % 2 = 0) (_hi : i < 21) :
    ∃ k ∈ List.range' 1 (2 ^ (340200 * t + 295385)),
      OeisA249609.isEvil ((2 ^ (340200 * t + 295385)).choose k) = true := by
  let a := 340200 * t + 295385
  have ha : 65 ≤ a := by dsimp [a]; omega
  have hres : (a - 65) % 642978000 + 65 = e := by
    dsimp [a]
    omega
  refine witness a 21 (by decide) ?_ ((column21 a ha).2 ?_)
  · exact le_trans (show 21 ≤ (2 : ℕ) ^ 65 by decide)
      (Nat.pow_le_pow_right (by decide) ha)
  · simpa only [hres] using hc

def H1 : Prop :=
  ∀ t : ℕ, t % 90 = 8 → t / 90 % 21 ∈ ([1, 2, 3, 4, 5, 6, 7, 11, 15, 18, 19, 20] : List ℕ) →
    ∃ k ∈ List.range' 1 (2 ^ (340200 * t + 295385)),
      OeisA249609.isEvil ((2 ^ (340200 * t + 295385)).choose k) = true

def H2 : Prop :=
  ∀ t : ℕ, t % 90 = 8 → t / 90 % 21 ∈ ([8, 9, 10, 12, 13, 14, 16, 17] : List ℕ) →
    ∃ k ∈ List.range' 1 (2 ^ (340200 * t + 295385)),
      OeisA249609.isEvil ((2 ^ (340200 * t + 295385)).choose k) = true

private theorem cover (i : Fin 21) :
    i.val ∈ ([0] : List ℕ) ∨ i.val ∈ ([1, 2, 3, 4, 5, 6, 7, 11, 15, 18, 19, 20] : List ℕ) ∨
      i.val ∈ ([8, 9, 10, 12, 13, 14, 16, 17] : List ℕ) := by
  fin_cases i <;> decide

set_option maxRecDepth 8000 in
theorem main : H1 → H2 → OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1.H2 := by
  intro h1 h2 t ht
  have ht' : t % 90 = 8 := by simpa using ht
  obtain h | h | h := cover ⟨t / 90 % 21, Nat.mod_lt _ (by decide)⟩
  · change t / 90 % 21 ∈ ([0] : List ℕ) at h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h

    exact haveWitness t 0 3016985 ht' h (by decide) parity21_0 (by decide)
  · exact h1 t ht' h
  · exact h2 t ht' h

end OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1
