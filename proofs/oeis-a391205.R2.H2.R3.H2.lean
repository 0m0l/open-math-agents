import OMAReductions.R_oeis_a391205_R2_H2_R3

/-!
# A391205. A 7 when the linear block has no outgoing carry

-- Credit: @Cameron-Lyons
-- Source: https://oeis.org/A391205
-- Source: https://lefttosolve.com/p/oeis-a391205.R2.H2.R3.H2 (@Zac0dev)
-- Source: https://lefttosolve.com/p/oeis-a391205 (@azmiozgen)
-- Source: https://lefttosolve.com/api/submissions/c0863b4593a9a92a42c518cd (my no-carry case)

Only the linear block needs to fit. The proof allows an arbitrary
carry from the quadratic block. First lift the low digits of a, using
the linear and quadratic tests. This rules out b = 2 and forces
a = 2 + 10^h u with h ≥ 6 for any long surviving case with b = 1.
Here u has nonzero units. Write r = h+s. Above the initial h digits,
the two tests become tests on k u and (k choose 2)(4u + 10^h u²).

For j < h the second term involving u² is invisible at position j.
Keep the first five places of the fractional part of u / 10^j.
Each new digit maps the five possible cells back into the same set.
At j = h the term involving u² enters. Its residue is already known
to four places, and in four transitions the set becomes empty.
An early end is excluded using the size condition and four specific
cubic tests, with the exact carry in each one.
-/

namespace CarrySeven

def clean (b : ℕ) (f : ℕ → ℕ) (j x : ℕ) : Bool :=
  x % 10 != 0 && (List.range 15).all fun k =>
    k*x*b^(k-1) / 10^j % 10 != 7 &&
    k.choose 2*f x*b^(k-2) / 10^j % 10 != 7

def survivors (b : ℕ) (f : ℕ → ℕ) : ℕ → List ℕ
  | 0 => [0]
  | j+1 => ((survivors b f j).flatMap fun x =>
      (List.range 10).map fun d => x + 10^j * d).filter (clean b f j)

lemma digit_eq {j m n : ℕ} (h : m ≡ n [MOD 10^(j+1)]) :
    m / 10^j % 10 = n / 10^j % 10 := by
  rw [pow_succ] at h
  rw [← Nat.mod_mul_right_div_self,← Nat.mod_mul_right_div_self]
  exact congrArg (fun v : ℕ => v / 10^j) h

lemma keep {b a J : ℕ} {f : ℕ → ℕ} (ha : a%10 ≠ 0)
    (cong : ∀ {n x y}, x ≡ y [MOD n] → f x ≡ f y [MOD n])
    (skip : ∀ k ≤ 14, ∀ j < J,
      k*a*b^(k-1) / 10^j % 10 ≠ 7 ∧
      k.choose 2*f a*b^(k-2) / 10^j % 10 ≠ 7) :
    a % 10^J ∈ survivors b f J := by
  induction J with
  | zero => simp [survivors,Nat.mod_one]
  | succ j ih =>
    rw [survivors]
    apply List.mem_filter.mpr
    constructor
    · apply List.mem_flatMap.mpr
      refine ⟨_,ih fun k hk i hi => skip k hk i (by omega),?_⟩
      refine List.mem_map.mpr ⟨a / 10^j % 10, List.mem_range.mpr (by omega),?_⟩
      rw [pow_succ, Nat.mod_mul]
    · rw [clean,Bool.and_eq_true]
      constructor
      · simp only [pow_succ,Nat.mod_mul_left_mod,bne_iff_ne]
        exact ha
      rw [List.all_eq_true]
      intro k hk
      have kl : k ≤ 14 := by have := List.mem_range.mp hk; omega
      have e : a % 10^(j+1) ≡ a [MOD 10^(j+1)] := Nat.mod_modEq _ _
      simp only [Bool.and_eq_true,bne_iff_ne,
        digit_eq ((e.mul_left k).mul_right (b^(k-1))),
        digit_eq (((cong e).mul_left (k.choose 2)).mul_right (b^(k-2)))]
      exact skip k kl j (by omega)

def square (x : ℕ) := x^2

def cubic (a r k : ℕ) := k.choose 3*a^3 + k.choose 2*a^2/10^r

def endOK (a r : ℕ) : Bool :=
  decide (100 ≤ a) && decide (14*a < 10^r) &&
    [4,7,9,10].all fun k => (List.range r).all fun j => cubic a r k/10^j%10 != 7

set_option maxRecDepth 4096 in
set_option maxHeartbeats 6000000 in
lemma even_last : survivors 2 square 6 = [] := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma long_start : (survivors 1 square 12).all (fun x => x%10^6 == 2) = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma short_end : (List.range 12).all (fun r =>
    ((survivors 1 square r).filter fun a => endOK a r) == []) = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
lemma mid_start : survivors 1 (fun x => 4*x) 5 = [20202,60202] := by decide +kernel

structure Free (a r : ℕ) : Prop where
  ha : 100 ≤ a
  hn : a%10 ≠ 0
  cap : 14*a < 10^r
  low : ∀ k ≤ 14, ∀ j < r, k*a/10^j%10 ≠ 7 ∧ k.choose 2*a^2/10^j%10 ≠ 7
  high : ∀ k ≤ 14, ∀ j < r, cubic a r k/10^j%10 ≠ 7

lemma start {a r : ℕ} (h : Free a r) : 12 ≤ r ∧ a%10^6 = 2 := by
  have pass (t : ℕ) (ht : t ≤ r) : a % 10^t ∈ survivors 1 square t := by
    apply keep h.hn (fun e => e.pow 2)
    intro k hk j hj
    simpa only [one_pow,Nat.mul_one,square] using h.low k hk j (by omega)
  have hr : 12 ≤ r := by
    by_contra! hr
    have empty := List.all_eq_true.mp short_end r (List.mem_range.mpr hr)
    have eq : ((survivors 1 square r).filter fun x => endOK x r) = [] :=
      eq_of_beq empty
    have m := pass r le_rfl
    rw [Nat.mod_eq_of_lt (show a < 10^r by have := h.cap; omega)] at m
    have ok : endOK a r = true := by
      simp only [endOK,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,bne_iff_ne]
      refine ⟨⟨h.ha,h.cap⟩,?_⟩
      intro k hk j hj
      simp at hk
      exact h.high k (by omega) j (List.mem_range.mp hj)
    have : a ∈ ((survivors 1 square r).filter fun x => endOK x r) :=
      List.mem_filter.mpr ⟨m,ok⟩
    rw [eq] at this
    exact List.not_mem_nil this
  refine ⟨hr,?_⟩
  have v : a%10^12%10^6 = 2 := eq_of_beq (List.all_eq_true.mp long_start _ (pass 12 hr))
  rwa [Nat.mod_mod_of_dvd _ (by decide : (10:ℕ)^6 ∣ 10^12)] at v

/-- A cell records five leading places of the fractional part of u/10^j. -/
def cell (u j : ℕ) := 100000*u/10^j % 100000

/-- For z ≤ 100000*y < z+c the digit of the integer part of y is
forced if the interval lies inside one unit interval. -/
def safe (z c : ℕ) : Bool :=
  c == 0 || z/100000%10 != 7 || decide ((z/100000+1)*100000 < z+c)

def moves (off x : ℕ) : Bool :=
  (List.range 15).all fun k =>
    safe (k*x) k && safe (4*k.choose 2*x + k.choose 2*off) (4*k.choose 2)

def advance (off : ℕ) (S : List ℕ) : List ℕ :=
  S.flatMap fun x => (((List.range 10).map fun d =>
    100000*d+x).filter (moves off)).map fun z => z/10

def middle : List ℕ := [2020,20202,32020,60202,66020]
def atOne : List ℕ := [202,32020,50202,60202]
def atTwo : List ℕ := [20020,40020,60020,65020,66020]
def atThree : List ℕ := [66002]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
lemma tables :
    (advance 0 middle).all (fun x => middle.contains x) = true ∧
    (advance 80400000 middle).all (fun x => atOne.contains x) = true ∧
    (advance 8040000 atOne).all (fun x => atTwo.contains x) = true ∧
    (advance 804000 atTwo).all (fun x => atThree.contains x) = true ∧
    advance 80400 atThree = [] := by decide +kernel

lemma test_safe {v B z c w : ℕ}
    (lo : (z+1000000*w)*B ≤ 100000*v)
    (hi : 100000*v < (z+c+1000000*w)*B)
    (av : v/B%10 ≠ 7) : safe z c = true := by
  simp only [safe,Bool.or_eq_true,beq_iff_eq,bne_iff_ne,decide_eq_true_eq]
  by_contra! e
  have eq : v/B = z/100000+10*w := by
    apply Nat.div_eq_of_lt_le
    · apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 100000)
      rw [← Nat.mul_assoc]
      exact (Nat.mul_le_mul_right B (by omega)).trans lo
    · apply Nat.lt_of_mul_lt_mul_left (a:=100000)
      rw [← Nat.mul_assoc]
      exact hi.trans_le (Nat.mul_le_mul_right B (by omega))
  omega

lemma valid {u t B off c m x : ℕ} (hb : 0 < B)
    (offeq : ∃ w, 100000*t = (off + 1000000*w)*B)
    (xx : 100000*u/B % 1000000 = x)
    (av : (c*u+m*t)/B%10 ≠ 7) : safe (c*x+m*off) c = true := by
  by_cases hc : c = 0
  · simp [hc,safe]
  obtain ⟨w,hw⟩ := offeq
  let y := 100000*u/B/1000000
  have hy : x + 1000000*y = 100000*u/B := by
    rw [← xx]; exact Nat.mod_add_div _ _
  have lo : (x+1000000*y)*B ≤ 100000*u := by rw [hy];exact Nat.div_mul_le_self _ _
  have hi : 100000*u < (x+1000000*y+1)*B := by
    rw [hy,Nat.mul_comm _ B];exact Nat.lt_mul_div_succ _ hb
  apply test_safe (w:=c*y+m*w) _ _ av
  · calc
      _ = c*((x+1000000*y)*B) + m*(100000*t) := by rw [hw]; ring
      _ ≤ c*(100000*u) + m*(100000*t) := Nat.add_le_add_right (Nat.mul_le_mul_left c lo) _
      _ = _ := by ring
  · calc
      _ = c*(100000*u) + m*(100000*t) := by ring
      _ < c*((x+1000000*y+1)*B) + m*(100000*t) :=
        Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_left hi (by omega)) _
      _ = _ := by rw [hw];ring

structure Clear (u h s : ℕ) : Prop where
  cap : 14*u < 10^s
  av : ∀ k ≤ 14, ∀ j < s, k*u/10^j%10 ≠ 7 ∧
    k.choose 2*(4*u+10^h*u^2)/10^j%10 ≠ 7
  high : ∀ k ≤ 14, ∀ j < 4,
    (k.choose 3*8 + k.choose 2*(4*u+10^h*u^2)/10^s)/10^j%10 ≠ 7

lemma transition {u h s j off : ℕ} {S : List ℕ} (a : Clear u h s) (js : j < s)
    (mem : cell u j ∈ S)
    (eq : ∃ w, 100000*(10^h*u^2) = (off+1000000*w)*10^j) :
    cell u (j+1) ∈ advance off S := by
  let N := 100000*u/10^j
  let x := N % 1000000
  apply List.mem_flatMap.mpr
  refine ⟨_,mem,List.mem_map.mpr ⟨x,List.mem_filter.mpr ⟨?_,?_⟩,?_⟩⟩
  · refine List.mem_map.mpr ⟨N / 100000 % 10,List.mem_range.mpr (by omega),?_⟩
    change 100000*(N / 100000 % 10)+N%100000 = N%1000000
    omega
  · apply List.all_eq_true.mpr
    intro k hk
    have lt : k ≤ 14 := by have := List.mem_range.mp hk; omega
    obtain ⟨l,q⟩ := a.av k lt j js
    rw [Bool.and_eq_true]
    constructor
    · simpa only [zero_mul,Nat.add_zero] using
        (valid (u:=u) (x:=x) (c:=k) (m:=0) (by positivity) eq rfl
          (by simpa only [zero_mul,Nat.add_zero] using l))
    · exact valid (u:=u) (x:=x) (c:=4*k.choose 2) (m:=k.choose 2) (by positivity) eq rfl
        (by rw [show 4*k.choose 2*u + k.choose 2*(10^h*u^2) =
          k.choose 2*(4*u+10^h*u^2) by ring];exact q)
  · rw [cell,pow_succ,← Nat.div_div_eq_div_mul]
    change N%1000000/10 = N/10%100000
    omega

lemma turn {u h s : ℕ} (a : Clear u h s) : h ≤ s+1 := by
  have bound : 144*u < 8*10^s := by
    have cap := a.cap
    cases s with
    | zero => norm_num at cap ⊢; omega
    | succ t =>
      rw [pow_succ] at cap ⊢
      have miss (k : ℕ) (hk : k ≤ 14) : ¬(7*10^t ≤ k*u ∧ k*u < 8*10^t) := by
        rintro ⟨l,r⟩
        have d : k*u/10^t = 7 := Nat.div_eq_of_lt_le l r
        exact (a.av k hk t (by omega)).1 (by rw [d])
      have := miss 11 (by decide)
      have := miss 12 (by decide)
      have := miss 13 (by decide)
      omega
  by_contra! hs
  obtain ⟨z,hz⟩ := Nat.exists_eq_add_of_le (show s+2 ≤ h by omega)
  have c := a.high 9 (by decide) 1 (by decide)
  norm_num [Nat.choose] at c
  have eq : 36*(4*u+10^h*u^2) = 144*u + 10^s*(3600*(10^z*u^2)) := by
    rw [hz,pow_add,pow_add];ring
  rw [eq,Nat.add_mul_div_left _ _ (by positivity : 0 < 10^s)] at c
  have low : 144*u / 10^s < 8 := (Nat.div_lt_iff_lt_mul (by positivity)).mpr bound
  generalize 144*u/10^s = p at c low
  omega

lemma middle_phase {u h s : ℕ} (a : Clear u h s) (hh : 6 ≤ h) (un : u%10 ≠ 0) :
    u^2 % 10000 = 804 ∧ ∀ j, 5 ≤ j → j ≤ h → j ≤ s → cell u j ∈ middle := by
  have cut := turn a
  have first : u % 10^5 ∈ survivors 1 (fun x => 4*x) 5 := by
    apply keep un (fun e => e.mul_left 4)
    intro k hk j hj
    obtain ⟨l,q⟩ := a.av k hk j (by omega)
    simp only [one_pow,Nat.mul_one]
    refine ⟨l,?_⟩
    have e : 4*u+10^h*u^2 ≡ 4*u [MOD 10^(j+1)] := by
      rw [Nat.add_comm (4*u)]
      apply Nat.ModEq.of_dvd (pow_dvd_pow 10 (show j+1 ≤ h by omega))
      exact Nat.ModEq.modulus_mul_add
    rwa [digit_eq (e.mul_left (k.choose 2))] at q
  rw [mid_start] at first
  simp at first
  have base : u % 10000 = 202 := by omega
  constructor
  · rw [Nat.pow_mod,base]
  intro j hj jm js
  induction j, hj using Nat.le_induction with
  | base =>
    have e : cell u 5 = u%10^5 := by
      rw [cell,show (10:ℕ)^5 = 100000 by decide,Nat.mul_div_cancel_left _ (by decide)]
    rw [e]
    simp [middle]; omega
  | succ j j5 ih =>
    obtain ⟨z,hz⟩ := Nat.exists_eq_add_of_le jm
    have t : cell u (j+1) ∈ advance 0 middle := by
      apply transition a (by omega) (ih (by omega) (by omega))
      refine ⟨10^z*u^2,?_⟩
      rw [hz,pow_add,pow_succ];ring
    exact List.contains_iff_mem.mp (List.all_eq_true.mp tables.1 _ t)

lemma final_cell {u h s : ℕ} (a : Clear u h s) :
    100000*u/10^s = cell u s ∧ cell u s < 10000 := by
  have cap := a.cap
  have v : 100000*u/10^s < 10000 := (Nat.div_lt_iff_lt_mul (by positivity)).mpr (by omega)
  rw [cell,Nat.mod_eq_of_lt (show 100000*u/10^s < 100000 by omega)]
  exact ⟨rfl,v⟩

lemma substep {S T : List ℕ}
    (e : S.all (fun x => T.contains x) = true) {x : ℕ} (m : x ∈ S) : x ∈ T :=
  List.contains_iff_mem.mp (List.all_eq_true.mp e _ m)

lemma finish {u h s : ℕ} (a : Clear u h s) (hh : 6 ≤ h) (un : u%10 ≠ 0) :
    False := by
  obtain ⟨sq,mid⟩ := middle_phase a hh un
  obtain ⟨v,hv⟩ : ∃ v, u^2 = 804 + 10000*v := by
    refine ⟨u^2/10000,?_⟩
    rw [← sq]; exact (Nat.mod_add_div _ _).symm
  have hs := turn a
  have cap := a.cap
  by_cases b : h = s+1
  · have c := a.high 4 (by decide) 1 (by decide)
    norm_num [Nat.choose] at c
    have eq : 6*(4*u+10^h*u^2) = 24*u + 10^s*(48240+600000*v) := by
      rw [hv,b,pow_succ];ring
    rw [eq,Nat.add_mul_div_left _ _ (by positivity : 0 < 10^s)] at c
    have low : 24*u / 10^s < 2 := (Nat.div_lt_iff_lt_mul (by positivity)).mpr (by omega)
    generalize 24*u/10^s = p at c low
    omega
  by_cases b' : h = s
  · have c := a.high 7 (by decide) 3 (by decide)
    norm_num [Nat.choose] at c
    have eq : 21*(4*u+10^h*u^2) = 84*u + 10^s*(16884+210000*v) := by
      rw [hv,b'];ring
    rw [eq,Nat.add_mul_div_left _ _ (by positivity : 0 < 10^s)] at c
    have low : 84*u / 10^s < 6 := (Nat.div_lt_iff_lt_mul (by positivity)).mpr (by omega)
    generalize 84*u/10^s = p at c low
    omega
  have one : cell u (h+1) ∈ atOne := by
    apply substep tables.2.1
    apply transition a (by omega) (mid h (by omega) le_rfl (by omega))
    refine ⟨1000*v,?_⟩
    rw [hv];ring
  obtain ⟨ef,cf⟩ := final_cell a
  by_cases b1 : s = h+1
  · rw [← b1] at one
    simp [atOne] at one
    have sm : 100000*u / 10^s < 203 := by omega
    have lt := (Nat.div_lt_iff_lt_mul (by positivity : 0 < 10^s)).mp sm
    have c := a.high 10 (by decide) 1 (by decide)
    norm_num [Nat.choose] at c
    have eq : 45*(4*u+10^h*u^2) = 180*u + 10^s*(3618+45000*v) := by
      rw [hv,b1,pow_succ];ring
    rw [eq,Nat.add_mul_div_left _ _ (by positivity : 0 < 10^s),
      Nat.div_eq_of_lt (show 180*u < 10^s by omega)] at c
    omega
  have two : cell u (h+2) ∈ atTwo := by
    apply substep tables.2.2.1
    apply transition a (by omega) one
    refine ⟨100*v,?_⟩
    rw [hv,pow_succ];ring
  by_cases b2 : s = h+2
  · rw [← b2] at two
    simp [atTwo] at two;omega
  have three : cell u (h+3) ∈ atThree := by
    apply substep tables.2.2.2.1
    apply transition a (by omega) two
    refine ⟨10*v,?_⟩
    rw [hv,pow_add];ring
  by_cases b3 : s = h+3
  · rw [← b3] at three
    simp [atThree] at three;omega
  have four : cell u (h+4) ∈ advance 80400 atThree := by
    apply transition a (by omega) three
    refine ⟨v,?_⟩
    rw [hv,pow_add];ring
  rw [tables.2.2.2.2] at four
  exact List.not_mem_nil four

lemma factor10 (n : ℕ) (hn : 0 < n) : ∃ i u : ℕ, n = 10^i*u ∧ u%10 ≠ 0 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases q : n%10 = 0
    · obtain ⟨i,u,e,v⟩ := ih (n/10) (by omega) (by omega)
      refine ⟨i+1,u,?_,v⟩
      rw [pow_succ',Nat.mul_assoc,← e];omega
    · exact ⟨0,n,by simp,q⟩

lemma split {a r : ℕ} (x : Free a r) :
    ∃ h u s : ℕ, a = 2+10^h*u ∧ 6 ≤ h ∧ u%10 ≠ 0 ∧ r = h+s := by
  have hx := (start x).2
  have ha := x.ha
  have cap := x.cap
  obtain ⟨i,u,e,v⟩ := factor10 (a/10^6) (by omega)
  have eq : a = 2+10^(6+i)*u := by
    rw [pow_add,Nat.mul_assoc,← e,← hx]
    exact (Nat.mod_add_div _ _).symm
  have t : 10^(6+i) < (10:ℕ)^r := by
    have t' : 10^(6+i) ≤ 10^(6+i)*u := Nat.le_mul_of_pos_right _ (by omega)
    omega
  have hr : 6+i ≤ r := by
    by_contra! bad
    exact (Nat.pow_le_pow_right (by decide : 0 < (10:ℕ)) bad.le).not_gt t
  exact ⟨6+i,u,r-(6+i),eq,by omega,v,by omega⟩

lemma transfer {u h s : ℕ} (a : Free (2+10^h*u) (h+s)) (hh : 6 ≤ h) : Clear u h s := by
  have large : 1000000 ≤ (10:ℕ)^h := Nat.pow_le_pow_right (by decide : 0 < (10:ℕ)) hh
  have sq (k : ℕ) (hk : k ≤ 14) :
      k.choose 2*(2+10^h*u)^2/10^h = k.choose 2*(4*u+10^h*u^2) := by
    have t : k.choose 2 ≤ 91 := Nat.choose_le_choose 2 hk
    rw [show k.choose 2*(2+10^h*u)^2 =
      4*k.choose 2 + 10^h*(k.choose 2*(4*u+10^h*u^2)) by ring,
      Nat.add_mul_div_left _ _ (by positivity : 0 < 10^h),
      Nat.div_eq_of_lt (show 4*k.choose 2 < 10^h by omega),Nat.zero_add]
  constructor
  · have cap := a.cap
    rw [pow_add] at cap
    apply Nat.lt_of_mul_lt_mul_left (a:=10^h)
    exact lt_of_le_of_lt (by rw [show 10^h*(14*u) = 14*(10^h*u) by ring];omega) cap
  · intro k hk j hj
    have e := a.low k hk (h+j) (by omega)
    have l : k*(2+10^h*u)/10^h = k*u := by
      rw [show k*(2+10^h*u) = 2*k+10^h*(k*u) by ring,
        Nat.add_mul_div_left _ _ (by positivity : 0 < 10^h),
        Nat.div_eq_of_lt (show 2*k < 10^h by omega),Nat.zero_add]
    rwa [pow_add,← Nat.div_div_eq_div_mul,← Nat.div_div_eq_div_mul,l,sq k hk] at e
  · intro k hk j hj
    have e := a.high k hk j (by omega)
    rw [cubic,pow_add,← Nat.div_div_eq_div_mul,sq k hk] at e
    have m : 2+10^h*u ≡ 2 [MOD 10^(j+1)] := by
      rw [Nat.add_comm 2]
      apply Nat.ModEq.of_dvd (pow_dvd_pow 10 (show j+1 ≤ h by omega))
      exact Nat.ModEq.modulus_mul_add
    rw [digit_eq (((m.pow 3).mul_left (k.choose 3)).add_right _)] at e
    exact e

end CarrySeven

open CarrySeven in
theorem OMA.solution : OMA.R_oeis_a391205_R2_H2_R3.H2 := by
  intro a b r ha hn hb hb' hr
  dsimp only
  intro _ fit _ av
  have cap := fit 14 (by decide)
  have big : b^14 < 10^r := by
    have pos : 0 < b^13 := by positivity
    rw [show (14:ℕ)-1 = 13 by decide] at cap
    rw [pow_succ]
    exact lt_of_le_of_lt (by rw [Nat.mul_comm];exact Nat.mul_le_mul_right _ (by omega))
      (lt_of_le_of_lt (Nat.le_add_right _ _) cap)
  have carry (k : ℕ) (hk : k ≤ 14) : b^k/10^r = 0 :=
    Nat.div_eq_of_lt ((Nat.pow_le_pow_right hb hk).trans_lt big)
  rw [carry 14 (by decide),Nat.add_zero] at cap
  exfalso
  interval_cases b
  · have h : Free a r := by
      refine ⟨ha,hn,?_,?_,?_⟩
      · simpa only [one_pow,Nat.mul_one] using cap
      · intro k hk j hj
        have m := (av k hk j hj).2
        rw [carry k hk] at m
        simpa only [one_pow,Nat.mul_one,Nat.add_zero] using And.intro m.1 m.2.1
      · intro k hk j hj
        simpa only [cubic,one_pow,Nat.mul_one] using (av k hk j hj).2.2.2
    obtain ⟨h',u,s,rfl,hh,un,rfl⟩ := split h
    exact finish (transfer h hh) hh un
  · have six : 6 ≤ r := by
      by_contra! he
      have ub := Nat.pow_le_pow_right (by decide : 0 < (10:ℕ)) (show r ≤ 5 by omega)
      norm_num at cap ub
      omega
    have m : a%10^6 ∈ survivors 2 square 6 := by
      apply keep hn (fun e => e.pow 2)
      intro k hk j hj
      have l := (av k hk j (by omega)).2
      rw [carry k hk,Nat.add_zero] at l
      exact ⟨l.1,l.2.1⟩
    rw [even_last] at m
    exact List.not_mem_nil m
