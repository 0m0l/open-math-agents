import OMAReductions.R_oeis_a131615_R1_H1_R1

/- The binary modular power proof follows IvanWest33’s merged reduction
   oeis-a131615.R1.H1.R1, Apache-2.0. -/

namespace DecimalOrbit
def bcd : Nat → Nat → Nat
  | 0, _ => 0
  | n+1, v => v%10 + 16*bcd n (v/10)

def rep : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | n+1, b, v => v + b * rep n b v

/-- A low bit in each hexadecimal digit records a decimal borrow. -/
def corr (mask x raw : Nat) := Nat.land mask (Nat.xor x (Nat.shiftRight (Nat.xor x raw) 4))

private theorem join_and {w a b c d : Nat} (ha : a < 2^w) (hc : c < 2^w) :
    (a + 2^w*b) &&& (c + 2^w*d) = (a &&& c) + 2^w * (b &&& d) := by
  let v := (a + 2^w*b) &&& (c + 2^w*d)
  have hm : v % 2^w = a &&& c := by
    simp [v, Nat.and_mod_two_pow, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt, *]
  have hd : v / 2^w = b &&& d := by
    simp [v, Nat.and_div_two_pow, Nat.add_mul_div_left, Nat.div_eq_of_lt, *]
  simpa only [← hm, ← hd] using (Nat.mod_add_div v (2^w)).symm

private theorem corr_rec (n x raw : Nat) :
    corr (1+16*n) x raw =
      ((x%2 + (x/16)%2 + (raw/16)%2)%2) + 16*corr n (x/16) (raw/16) := by
  let v := x ^^^ ((x ^^^ raw) >>> 4)
  have hv : corr (1+16*n) x raw = (1 &&& (v%16)) + 16*(n &&& (v/16)) := by
    convert join_and (w:=4) (a:=1) (b:=n) (c:=v%16) (d:=v/16) (by decide) (Nat.mod_lt _ (by decide)) using 1
    · simp [corr, v, Nat.mod_add_div]
    · rfl
  rw [hv, Nat.one_and_eq_mod_two]
  have h : v / 16 = (x / 16) ^^^ (((x / 16) ^^^ (raw / 16)) >>> 4) := by
    simp only [v, show (16:Nat) = 2^4 from rfl, Nat.xor_div_two_pow,
      Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, Nat.xor_div_two_pow]
  rw [h]
  change (v%16)%2 + _ = _ + _
  congr 1
  simp only [v, Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 16), Nat.xor_mod_two_eq,
    Nat.shiftRight_eq_div_pow,
    Nat.xor_div_two_pow]
  change (x + ((x/16) ^^^ (raw/16))) % 2 = _
  rw [Nat.add_mod, Nat.xor_mod_two_eq]
  omega

private theorem carry (n v c : Nat) (hc : c ≤ 8) :
    ∃ u, 15*bcd n v + c = bcd n (9*v+c) + 6*corr (rep n 16 1) (bcd n v) (15*bcd n v+c)
      + 16^n * u := by
  induction n generalizing v c with
  | zero => exact ⟨c, by simp [bcd, corr, rep]⟩
  | succ n ih =>
    let d := v%10
    let t := v/10
    let q := (9*d+c)/10
    have hd : d < 10 := Nat.mod_lt _ (by decide)
    have hq : q ≤ 8 := by dsimp [q]; omega
    have hx : v = d + 10*t := (Nat.mod_add_div _ _).symm
    have hq' : (15*d+c)/16 = q := by dsimp [q]; omega
    have hr : (15*d+c)%16 = (9*d+c)%10 + 6*((d%2+q%2)%2) := by
      dsimp [q]
      omega
    have hraw : (15*(d+16*bcd n t)+c)/16 = 15*bcd n t+q := by omega
    have hpar : ((d+16*bcd n t)%2 + ((d+16*bcd n t)/16)%2 +
        ((15*(d+16*bcd n t)+c)/16)%2)%2 = (d%2+q%2)%2 := by
      rw [hraw, show (d+16*bcd n t)/16 = bcd n t by omega]
      omega
    have hdiv : (9*v+c)/10 = 9*t+q := by dsimp [q]; omega
    have hrem : (9*v+c)%10 = (9*d+c)%10 := by omega
    obtain ⟨u, hu⟩ := ih t q hq
    refine ⟨u, ?_⟩
    simp only [bcd, rep, hdiv, hrem, corr_rec, pow_succ']
    change 15*(d+16*bcd n t)+c = _ + 6*(_ + 16*corr _ ((d+16*bcd n t)/16)
      ((15*(d+16*bcd n t)+c)/16)) + _
    rw [hpar, hraw, show (d+16*bcd n t)/16 = bcd n t by omega]
    rw [Nat.mul_assoc 16 (16^n) u]
    omega

def D : Nat := 2^512
def B : Nat := 2^516
def ones : Nat := rep 128 16 1
def bits (x r : Nat) := x ^^^ ((x ^^^ r) >>> 4)

private theorem bcd_bound (n v : Nat) : bcd n v < 16^n := by
  induction n generalizing v with
  | zero => simp [bcd]
  | succ n ih =>
    simp only [bcd, pow_succ']
    have := ih (v/10)
    omega

private theorem maskLow {a u v : Nat} (ha : a < D) (h : u % D = v % D) :
    a &&& u = a &&& v := by
  have e (z : Nat) : a &&& z = a &&& (z % D) := by
    rw [← Nat.mod_eq_of_lt (lt_of_le_of_lt Nat.and_le_left ha), D, Nat.and_mod_two_pow,
      Nat.mod_eq_of_lt (show a < 2^512 from ha)]
  rw [e u, e v, h]

private theorem masked (a m v low high : Nat) (ha : a < D) (hh : v/B=high)
    (hl : v%D=low%D) : (a+B*m) &&& v = (a &&& low) + B*(m &&& high) := by
  have h := join_and (w:=516) (a:=a) (b:=m) (c:=v%B) (d:=v/B)
    (lt_trans ha (by decide +kernel : D < B)) (Nat.mod_lt _ (by decide +kernel))
  change (a+B*m) &&& ((v%B)+B*(v/B)) = (a &&& (v%B)) + B*(m &&& (v/B)) at h
  rw [Nat.mod_add_div] at h
  rw [h, hh, maskLow ha (v:=low) (by rw [Nat.mod_mod_of_dvd _ (by decide +kernel : D ∣ B), hl])]

private theorem split_high (x h : Nat) (hx : x < B) : (x+B*h)/B = h := by
  rw [Nat.add_mul_div_left _ _ (by decide +kernel), Nat.div_eq_of_lt hx, Nat.zero_add]

private theorem split_low (x h : Nat) (w : Nat) (hw : w ∣ B) :
    (x+B*h)%w = x%w := Nat.ModEq.add_left_cancel' 0 (by
      simpa using (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left hw h)).add_left x)

private theorem bits_high (x r : Nat) :
    bits x r / B = bits (x/B) (r/B) := by
  simp only [bits, B, Nat.xor_div_two_pow, Nat.shiftRight_eq_div_pow,
    Nat.div_div_eq_div_mul, Nat.xor_div_two_pow]
  rw [Nat.mul_comm ((2:Nat)^4)]

private theorem shr_low (x y w : Nat) (h : x % (2^w*D) = y % (2^w*D)) :
    (x >>> w)%D = (y >>> w)%D := by
  rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, ← Nat.mod_mul_right_div_self x,
    ← Nat.mod_mul_right_div_self y, h]

private theorem bits_low (x r hi hr : Nat) :
    bits (x+B*hi) (r+B*hr) % D = bits x r % D := by
  have hx : (x+B*hi)%D = x%D := split_low _ _ _ (by decide +kernel)
  have he : ((x+B*hi) ^^^ (r+B*hr)) % B = (x ^^^ r)%B := by
    simp only [B, Nat.xor_mod_two_pow, Nat.add_mul_mod_self_left]
  simpa only [bits, D, Nat.xor_mod_two_pow] using
    congrArg₂ (fun a b : Nat => a ^^^ b) hx (shr_low _ _ 4 (by rw [show 2^4*D = B by decide +kernel]; exact he))

/-- Multiplication by fifteen produces the carries for decimal multiplication by nine.
    Each borrowing digit requires a correction of six before dropping the guard digit. -/
def step (digits body x : Nat) : Nat :=
  let raw := 15*x
  Nat.land body (Nat.sub raw (6*corr digits x raw))
def packed : List Nat → Nat
  | [] => 0
  | v::vs => bcd 128 v + B*packed vs

private theorem bound128 (v : Nat) : bcd 128 v < D := by
  rw [show D = 16^128 by decide +kernel]
  exact bcd_bound _ _

private theorem raw_bound (v : Nat) : 15*bcd 128 v < B := by
  have := bound128 v
  have : B = 16*D := by decide +kernel
  omega

set_option maxRecDepth 3000 in
private theorem step_aux (vs : List Nat) :
    ∃ z, 15*packed vs = z + 6*corr (rep vs.length B ones) (packed vs) (15*packed vs) ∧
      packed (vs.map (9*·)) = rep vs.length B (D-1) &&& z := by
  induction vs with
  | nil => exact ⟨0, by decide +kernel⟩
  | cons v vs ih =>
    obtain ⟨z, hz, hz'⟩ := ih
    obtain ⟨u, hu⟩ := carry 128 v 0 (by decide)
    simp only [Nat.add_zero] at hu
    change 15*bcd 128 v = bcd 128 (9*v) + 6*corr ones (bcd 128 v) (15*bcd 128 v)
      + 16^128*u at hu
    rw [show 16^128 = D from by decide +kernel] at hu
    let y := bcd 128 (9*v) + D*u
    have hy : y < B := by have := raw_bound v; dsimp [y]; omega
    have hLo : bcd 128 v < B := lt_trans (bound128 _) (by decide +kernel)
    have hm : ones < D := by decide +kernel
    let x := bcd 128 v
    let h := packed vs
    have split : 15*(x+B*h) = 15*x + B*(15*h) := by ring
    have hc : corr (ones+B*rep vs.length B ones) (x+B*h) (15*(x+B*h)) =
        corr ones x (15*x) + B*corr (rep vs.length B ones) h (15*h) := by
      rw [split]
      change (ones+B*_) &&& bits _ _ = (ones &&& bits _ _) + B*(_ &&& bits _ _)
      apply masked _ _ _ _ _ hm
      · rw [bits_high, split_high _ _ hLo, split_high _ _ (raw_bound v)]
      · apply bits_low
    refine ⟨y + B*z, ?_, ?_⟩
    · change 15*(x+B*h) = y+B*z + 6*corr (ones+B*rep vs.length B ones) (x+B*h) (15*(x+B*h))
      rw [hc, split]
      change 15*h = _ at hz
      have e : 15*x = y + 6*corr ones x (15*x) := by dsimp [x,y]; omega
      calc
        _ = (y+6*corr ones x (15*x)) + B*(z + 6*corr (rep vs.length B ones) h (15*h)) := congrArg₂ (fun a b : Nat => a+B*b) e hz
        _ = _ := by ring
    · change bcd 128 (9*v) + B * packed (vs.map (9*·)) =
        (D-1+B*rep vs.length B (D-1)) &&& (y+B*z)
      rw [masked (D-1) _ (y+B*z) (bcd 128 (9*v)) z (by decide +kernel)
        (split_high _ _ hy) (by dsimp [y]; simp [split_low _ _ _ (by decide +kernel : D ∣ B),
          Nat.add_mul_mod_self_left])]
      rw [hz', Nat.and_comm (D-1), D, Nat.and_two_pow_sub_one_eq_mod,
        Nat.mod_eq_of_lt (show bcd 128 (9*v) < 2^512 from bound128 _)]

private theorem step_correct (vs : List Nat) :
    step (rep vs.length B ones) (rep vs.length B (D-1)) (packed vs) = packed (vs.map (9*·)) := by
  obtain ⟨z,h,e⟩ := step_aux vs
  change _ &&& (15*packed vs - 6*corr (rep vs.length B ones) (packed vs) (15*packed vs)) = _
  rw [show 15*packed vs - 6*corr (rep vs.length B ones) (packed vs) (15*packed vs) = z by omega]
  exact e.symm
def marked (digits x : Nat) := (8*digits) &&& ((x+digits) ^^^ x)

private theorem marker_rec (n v : Nat) :
    marked (rep (n+1) 16 1) (bcd (n+1) v) =
      (if v%10=7 then 8 else 0) + 16*marked (rep n 16 1) (bcd n (v/10)) := by
  let d := v%10
  let h := bcd n (v/10)
  let m := rep n 16 1
  have hd : d < 10 := Nat.mod_lt _ (by decide)
  let z := ((d+16*h)+(1+16*m)) ^^^ (d+16*h)
  have za : (d+16*h)+(1+16*m) = (d+1)+16*(h+m) := by ring
  have zh : z/16 = (h+m) ^^^ h := by
    change z/2^4 = _
    simp only [z, za, Nat.xor_div_two_pow]
    change ((d+1+16*(h+m))/16 ^^^ ((d+16*h)/16)) = _
    rw [show (d+1+16*(h+m))/16 = h+m by omega, show (d+16*h)/16 = h by omega]
  have zl : z%16 = (d+1) ^^^ d := by
    change z%2^4 = _
    simp only [z, za, Nat.xor_mod_two_pow]
    change ((d+1+16*(h+m))%16 ^^^ ((d+16*h)%16)) = _
    rw [show (d+1+16*(h+m))%16 = d+1 by omega, show (d+16*h)%16 = d by omega]
  have lo := (by decide : ∀ i : Fin 10, (8 &&& ((i.val+1) ^^^ i.val)) =
      (if i.val=7 then 8 else 0)) ⟨d,hd⟩
  have hx := join_and (w:=4) (a:=8) (b:=8*m) (c:=z%16) (d:=z/16)
    (by decide) (Nat.mod_lt _ (by decide))
  change (8+16*(8*m)) &&& (z%16+16*(z/16)) = _ at hx
  rw [Nat.mod_add_div, zl, zh, lo] at hx
  change 8*(1+16*m) &&& z = _
  rwa [show 8*(1+16*m) = 8+16*(8*m) by ring]

def absent : Nat → Nat → Bool
  | 0, _ => true
  | n+1, v => decide (v%10 ≠ 7) && absent n (v/10)

private theorem flag_zero (n v : Nat) :
    marked (rep n 16 1) (bcd n v) = 0 ↔ absent n v = true := by
  induction n generalizing v with
  | zero => simp [marked,rep, bcd, absent]
  | succ n ih => rw [marker_rec]; by_cases e : v%10=7 <;> simp [absent,e,ih]

/-- Subtracting the marked digits leaves the guard bit set exactly in the lanes with no seven. -/
def miss (lo hi ds x : Nat) := lo &&& ((hi - marked ds x) >>> 512)

def counts : List Nat → Nat
  | [] => 0
  | v::vs => (absent 128 v).toNat + B*counts vs

set_option maxRecDepth 3000 in
private theorem mark_aux (vs : List Nat) :
    ∃ z, rep vs.length B D = z + (marked (rep vs.length B ones) (packed vs)) ∧
      rep vs.length B 1 &&& (z >>> 512) = counts vs := by
  induction vs with
  | nil => exact ⟨0, by decide +kernel⟩
  | cons v vs ih =>
    obtain ⟨z,hz,he⟩ := ih
    let x := bcd 128 v
    let f := marked ones x
    have hf : f < D := lt_of_le_of_lt Nat.and_le_left (by decide +kernel : 8*ones < D)
    have h0 : D-f < B := lt_of_le_of_lt (Nat.sub_le _ _) (by decide +kernel)
    have hx : x < B := lt_trans (bound128 _) (by decide +kernel)
    have hflags : marked (ones+B*rep vs.length B ones) (x+B*packed vs) =
        f+B*(marked (rep vs.length B ones) (packed vs)) := by
      let m := rep vs.length B ones
      let h := packed vs
      change (8*(ones+B*m)) &&& (((x+B*h)+(ones+B*m)) ^^^ (x+B*h)) = _
      rw [show 8*(ones+B*m) = (8*ones)+B*(8*m) by ring,
        show (x+B*h)+(ones+B*m) = (x+ones)+B*(h+m) by ring]
      apply masked _ _ _ ((x+ones) ^^^ x) ((h+m) ^^^ h) (by decide +kernel)
      · unfold B
        rw [Nat.xor_div_two_pow]
        change ((x+ones+B*(h+m))/B ^^^ ((x+B*h)/B)) = _
        rw [split_high _ _ (by have := bound128 v; have : ones < D := by decide +kernel
                               have : 2*D < B := by decide +kernel
                               dsimp [x]; omega), split_high _ _ hx]
      · simp only [D, Nat.xor_mod_two_pow]
        rw [split_low _ _ _ (by decide +kernel), split_low _ _ _ (by decide +kernel)]
    refine ⟨(D-f)+B*z, ?_, ?_⟩
    · change D+B*rep vs.length B D = ((D-f)+B*z)+marked (ones+B*rep vs.length B ones) (x+B*packed vs)
      rw [hflags, hz, Nat.mul_add]
      omega
    · let a := D-f+B*z
      have ha : a/B = z := split_high _ _ h0
      have heq := join_and (w:=516) (a:=1) (b:=rep vs.length B 1)
        (c:=(a >>> 512)%B) (d:=(a >>> 512)/B) (by decide +kernel) (Nat.mod_lt _ (by decide +kernel))
      change (1+B*rep vs.length B 1) &&& ((a >>> 512)%B+B*((a >>> 512)/B)) = _ at heq
      rw [Nat.mod_add_div] at heq
      change (1+B*rep vs.length B 1) &&& (a >>> 512) = _
      rw [heq]
      have hh : (a >>> 512)/B = z >>> 512 := by
        rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul,
          Nat.mul_comm, ← Nat.div_div_eq_div_mul, ha]
      rw [hh,he,Nat.one_and_eq_mod_two,Nat.mod_mod_of_dvd _ (by decide +kernel : 2 ∣ B)]
      rw [Nat.shiftRight_eq_div_pow]
      change a/D%2 + B*counts vs = (absent 128 v).toNat + B*counts vs
      congr 1
      have hs : a/D = (D-f)/D + 16*z := by
        dsimp [a]
        rw [show B*z = D*(16*z) by rw [show B = D*16 by decide +kernel, Nat.mul_assoc],
          Nat.add_mul_div_left _ _ (by decide +kernel)]
      rw [hs]
      have iz := flag_zero 128 v
      change f=0 ↔ _ at iz
      by_cases e : f=0
      · simp [e,iz.mp e, Nat.div_self (by decide +kernel : 0<D)] <;> omega
      · have t : (D-f)/D = 0 := Nat.div_eq_of_lt (by omega)
        have hfalse : absent 128 v = false := Bool.eq_false_iff.mpr (fun h => e (iz.mpr h))
        simp [t,hfalse] <;> omega

private theorem miss_correct (vs : List Nat) :
    miss (rep vs.length B 1) (rep vs.length B D) (rep vs.length B ones) (packed vs) = counts vs := by
  obtain ⟨z,h,he⟩ := mark_aux vs
  unfold miss
  rwa [show rep vs.length B D - (marked (rep vs.length B ones) (packed vs)) = z by omega]

set_option maxRecDepth 3000 in
private theorem counts_mod (vs : List Nat) :
    counts vs ≡ vs.countP (absent 128) [MOD B-1] := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    have hB : B ≡ 1 [MOD B-1] := by decide +kernel
    have hc := (hB.mul ih).add_left (absent 128 v).toNat
    cases he : absent 128 v <;> simpa [counts, List.countP_cons, add_comm, he] using hc

def scan (twice : Bool) (digits body lo hi : Nat) : Nat → Nat → Nat → Nat :=
  Nat.rec (fun _ acc => acc) fun _ next x acc =>
    let y := step digits body x
    next (if twice then step digits body y else y) (acc + miss lo hi digits x)

def stride (twice : Bool) := if twice then 4 else 2

def cover (s : Nat) : Nat → List Nat → List Nat
  | 0, _ => []
  | n+1, xs => xs ++ cover s n (xs.map (·+s))

def pow3 (k : Nat) : Nat := 3^k
def good (k : Nat) := absent 128 (pow3 k)

set_option maxRecDepth 3000 in
private theorem scan_sound (t : Bool) (n : Nat) (xs : List Nat) (a : Nat) :
    scan t (rep xs.length B ones) (rep xs.length B (D-1)) (rep xs.length B 1)
        (rep xs.length B D) n (packed (xs.map pow3)) a ≡
      a + (cover (stride t) n xs).countP good [MOD B-1] := by
  induction n generalizing a xs with
  | zero => simp [scan,cover, Nat.ModEq.refl]
  | succ n ih =>
    let vs := xs.map pow3
    have len : vs.length = xs.length := List.length_map _
    have hm := miss_correct vs
    rw [len] at hm
    have st := step_correct vs
    rw [len] at st
    have st' := step_correct (vs.map (9*·))
    simp only [List.length_map, len] at st'
    have e : (if t then step (rep xs.length B ones) (rep xs.length B (D-1))
        (step (rep xs.length B ones) (rep xs.length B (D-1)) (packed vs))
        else step (rep xs.length B ones) (rep xs.length B (D-1)) (packed vs)) =
        packed ((xs.map (·+stride t)).map pow3) := by
      cases t
      · rw [if_neg (by decide), st]
        apply congrArg packed
        simp only [vs, List.map_map]
        apply List.map_congr_left
        intro k _
        change 9*3^k = 3^(k+2)
        rw [pow_add, Nat.mul_comm]; rfl
      · rw [if_pos rfl, st, st']
        apply congrArg packed
        simp only [vs, List.map_map]
        apply List.map_congr_left
        intro k _
        change 9*(9*3^k) = 3^(k+4)
        rw [pow_add, Nat.mul_comm (3^k), ← Nat.mul_assoc]; rfl
    have hnext := ih (xs.map (·+stride t)) (a+counts vs)
    simp only [List.length_map] at hnext
    change scan t _ _ _ _ n _ (a+miss _ _ _ (packed vs)) ≡ _ [MOD B-1]
    rw [hm,e]
    apply hnext.trans
    rw [cover, List.countP_append]
    have ha := ((counts_mod vs).add_left a).add_right ((cover (stride t) n
      (xs.map (·+stride t))).countP good)
    simpa only [vs, List.countP_map, ← Nat.add_assoc, show (absent 128 ∘ pow3) = good from rfl] using ha

def M : Nat := 10^128

private theorem bcd_mod (n v : Nat) : bcd n (v % 10^n) = bcd n v := by
  induction n generalizing v with
  | zero => rfl
  | succ n ih =>
    simp only [bcd, pow_succ', Nat.mod_mul_right_div_self,
      Nat.mod_mod_of_dvd _ (dvd_mul_right 10 _), ih]

def line : Nat → Nat → Nat → List Nat
  | 0, _, _ => []
  | n+1, k, g => k :: line n (k+g) g


def K : Nat := 2^1279
def S : Nat := 2^851
def U : Nat := 2^426
def Z : Nat := 2^1275-1

def tape (b : Nat) : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n+1, f => f 0 + b*tape b n (fun j => f (j+1))

def coeff (j : Nat) := (S+10^j-1)/10^j

/-- The fixed-point reciprocals determine exact quotients throughout the input range. -/
private theorem table_bound : ∀ i : Fin 128,
    S ≤ coeff i * 10^i.val ∧ M*(coeff i*10^i.val-S)<S ∧ M*coeff i<K := by decide +kernel

private theorem quotient_correct (v j : Nat) (hv : v<M) (hj : j<128) :
    (v*coeff j)/S = v/10^j := by
  let d := 10^j
  let c := coeff j
  have hd : 0 < d := Nat.pow_pos (by decide)
  obtain ⟨hlo,hhi,_⟩ := table_bound ⟨j,hj⟩
  change S≤c*d at hlo
  change M*(c*d-S)<S at hhi
  have eq : c*d=S+(c*d-S) := by omega
  have a : (v/d)*d ≤ v := Nat.div_mul_le_self _ _
  have b : v < (v/d+1)*d := by rw [Nat.mul_comm]; exact Nat.lt_mul_div_succ v hd
  have low : (v/d)*S ≤ v*c := calc
    _ ≤ (v/d)*(c*d) := Nat.mul_le_mul_left _ hlo
    _ = ((v/d)*d)*c := by ring
    _ ≤ v*c := Nat.mul_le_mul_right _ a
  have high : v*c < (v/d+1)*S := by
    apply Nat.lt_of_mul_lt_mul_right (a:=d)
    calc
      v*c*d = v*S+v*(c*d-S) := by rw [Nat.mul_assoc]; exact congrArg (v*·) eq |>.trans (Nat.mul_add _ _ _)
      _ < v*S+S := Nat.add_lt_add_left ((Nat.mul_le_mul_right _ hv.le).trans_lt hhi) _
      _ = (v+1)*S := by ring
      _ ≤ ((v/d+1)*d)*S := Nat.mul_le_mul_right _ b
      _ = (v/d+1)*S*d := by ring
  exact Nat.div_eq_of_lt_le low high

private theorem tape_mul (n x : Nat) (f : Nat → Nat) :
    x*tape K n f = tape K n (fun j => x*f j) := by
  induction n generalizing f with
  | zero => simp [tape]
  | succ n ih =>
    simp only [tape, Nat.mul_add]
    rw [← Nat.mul_assoc, Nat.mul_comm x K, Nat.mul_assoc, ih]

private theorem tape_ext (n : Nat) (f g : Nat → Nat) (h : ∀ j<n, f j=g j) :
    tape K n f = tape K n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    rw [tape,tape,h 0 (by omega),ih (fun j => f (j+1)) (fun j => g (j+1)) (fun j hj => h _ (by omega))]

private theorem extract (n : Nat) (f : Nat → Nat)
    (h : ∀ j<n, f j<K ∧ f j/S<U) :
    ((tape K n f) >>> 851) &&& rep n K (U-1) = tape K n (fun j => f j/S) := by
  induction n generalizing f with
  | zero => simp [tape,rep]
  | succ n ih =>
    let x := f 0
    let rest := tape K n (fun j => f (j+1))
    obtain ⟨hx,hq⟩ := h 0 (by omega)
    have hh : ((x+K*rest)>>>851)/K = rest>>>851 := by
      rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
        Nat.div_div_eq_div_mul,Nat.mul_comm (2^851) K,← Nat.div_div_eq_div_mul,
        Nat.add_mul_div_left _ _ (by decide +kernel : 0<K),Nat.div_eq_of_lt hx, Nat.zero_add]
    let y := (x+K*rest)>>>851
    have hl : (y%K)%U=x/S := by
      rw [Nat.mod_mod_of_dvd _ (by decide +kernel : U ∣ K)]
      dsimp only [y]
      rw [Nat.shiftRight_eq_div_pow]
      change (x+K*rest)/S%U=x/S
      rw [show K*rest=S*(U*(4*rest)) by rw [show K=S*U*4 by decide +kernel]; ring,
        Nat.add_mul_div_left _ _ (by decide +kernel : 0<S),Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hq]
    have eq := join_and (w:=1279) (a:=y%K) (b:=y/K) (c:=U-1) (d:=rep n K (U-1))
      (Nat.mod_lt _ (by decide +kernel)) (by decide +kernel)
    change (y%K+K*(y/K)) &&& (U-1+K*rep n K (U-1)) =
      ((y%K) &&& (U-1)) + K*((y/K) &&& rep n K (U-1)) at eq
    rw [Nat.mod_add_div] at eq
    change y &&& (U-1+K*rep n K (U-1)) = _
    rw [eq,show (y%K &&& (U-1))=x/S from (Nat.and_two_pow_sub_one_eq_mod _ 426).trans hl,
      hh,ih (fun j => f (j+1)) (fun j hj => h _ (by omega))]
    rfl

private theorem tape_shorten (n v : Nat) (hv : v<10^n) :
    tape K (n+1) (fun j => v/10^j) = tape K n (fun j => v/10^j) := by
  induction n generalizing v with
  | zero =>
    have : v=0 := by simpa using hv
    subst v
    simp [tape]
  | succ n ih =>
    change v/10^0 + K*tape K (n+1) (fun j => v/10^(j+1)) = v/10^0 + K*tape K n (fun j => v/10^(j+1))
    simp only [pow_succ' 10, ← Nat.div_div_eq_div_mul]
    rw [ih (v/10) (by rw [Nat.div_lt_iff_lt_mul (by decide)]; simpa [pow_succ] using hv)]

private theorem shifted_quotients (v : Nat) (hv : v<M) :
    tape K 128 (fun j => v/10^j) >>> 1279 = tape K 128 (fun j => v/10^(j+1)) := by
  rw [Nat.shiftRight_eq_div_pow]
  change (v/10^0 + K*tape K 127 (fun j => v/10^(j+1)))/K = _
  rw [Nat.add_mul_div_left _ _ (by decide +kernel : 0<K)]
  have hx : v < K := hv.trans (by decide +kernel)
  simp only [pow_zero,Nat.div_one,Nat.div_eq_of_lt hx,Nat.zero_add,pow_succ' 10, ← Nat.div_div_eq_div_mul]
  exact (tape_shorten 127 (v/10) ((Nat.div_lt_iff_lt_mul (by decide)).mpr hv)).symm

private theorem tape_sub (n v : Nat) :
    tape K n (fun j => v/10^j) =
      tape K n (fun j => v/10^j%10) + 10*tape K n (fun j => v/10^(j+1)) := by
  induction n generalizing v with
  | zero => simp [tape]
  | succ n ih =>
    simp only [tape, pow_zero,Nat.div_one,pow_succ' 10,← Nat.div_div_eq_div_mul]
    have it := ih (v/10)
    simp only [pow_succ' 10, ← Nat.div_div_eq_div_mul] at it
    rw [it]
    have hv := Nat.mod_add_div v 10
    linear_combination -hv

private theorem dig_mod (n v : Nat) :
    tape K n (fun j => v/10^j%10) ≡ bcd n v [MOD Z] := by
  induction n generalizing v with
  | zero => rfl
  | succ n ih =>
    simp only [tape,bcd,pow_succ' 10,← Nat.div_div_eq_div_mul,pow_zero,Nat.div_one]
    exact (((by decide +kernel : K ≡ 16 [MOD Z]).mul (ih (v/10))).add_left _)

private def reciprocals : Nat := 0x45511606df7b077235e6f83d211d54b5a6c1f3e1f05e9ffe38a354ded71bc5e9ebec235ddd031c2f1a77168c5e7e58f52f4960fafa2c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000056a55b889759c94ec360b64c6964a9e3107270da6c7647fdc6cc2a168ce2b76466e72c355443e33ae114dc2f761def327b1bb939b8b540000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006c4eb26abd303ba27438e3df83bdd45bd48f0d110793d9fd387f349c301b653d80a0f742a954dc09995a133b53a56aff19e2a78826e2780000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000087625f056c7c4a8b11471cd764ad4972c9b2d0554978d07c869f01c33c223e8ce0c9351353aa130bffb0980a288ec5bee05b516a309b0d00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a93af6c6c79b5d2dd598e40d3dd89bcf7c1f846a9bd7049ba846c2340b2ace3018fb8258289497ceff9cbe0cb2b2772e987225c4bcc1cfa0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d389b478798234794aff1d108d4ec2c35b27658542ccc5c2925872c10df581bc1f3a62ee32b9bdc2bf83ed8fdf5f14fa3e8eaf35ebf24374000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001086c219697e2c1979dbee454b0a2737431f13ee6937ff73336ee8f715172e22b2708fba9bf682d336f64e8f3d736da38ce325b0366eed4508000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000014a8729fc3ddb71fd852e9d69dccb10513e6d8ea0385ff50004aa334da5cf9ab5f0cb3a942f4238804b3e2330cd0490c701bef1c440aa89647000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000019d28f47b4d524e7ce67a44c453fdd4658e08f2484677f24005d4c0210f4381636cfe09393b12c6a05e0dabfd0045b4f8c22eae3550d52bbd8400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020473319a20a6e21c2018d5f568fd497ef18b2eda5815eed00749f029531461bc483d8b8789d77848759116fc40572236f2ba59c2a50a76ace34000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002858ffe00a8d09aa3281f0b72c33c9bdeadedfa90ee1b6a84091c6c33a7d97a2b5a4cee696c4d565a92f55cbb506ceac4af68f0334e4d14581be00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000326f3fd80d304c14bf226ce4f740bc2d65969793529a245250b63874091cfd8b630e02a03c760abf137b2b3ea24882575db432c4021e0596e22d400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003f0b0fce107c5f19eeeb081e3510eb38befc3d782740ad66e4e3c6910b643cee3bd183484b938d6ed859f60e4adaa2ed35213f7502a586fc9ab8820000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004ecdd3c1949b76e06aa5ca25c2552606eebb4cd63110d8c09e1cb8354e3d4c29cac5e41a5e7870ca8e707391dd914ba882698f52434ee8bbc166a0c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000628148b1f9c25498854f3caf32ea6f88aa6a200bbd550ef0c5a3e642a1cc9f343d775d20f6168cfd320c907654f59e92a303f326d422a2eab1c048f000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007b219ade7832e9bea6a30bdaffa50b6ad504a80eacaa52acf70cdfd34a3fc7014cd53469339c303c7e8fb493ea3306374bc4eff0892b4ba55e305b25000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000099ea0196163fa42e504bced1bf8e4e458a45d21257d4e75834d017c81ccfb8c1a00a818380833c4b9e33a1b8e4bfc7c51eb62becab761e8eb5bc71ed4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c06481fb9bcf8d39e45ec2862f71e1d6ecd74696edca212e42041dba2403a6f2080d21e460a40b5e85c08a271defb9b66663b6e7d653a632632b8e688c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f07da27a82c370885d767327bb4e5a4ca80d183ca93ca979d2852528ad0490ae8a106a5d78cd0e362730acb0e56ba823fffca4a1cbe88fbefbf67202ab000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000012c9d0b1923744caa74d40ff1aa21f0dfd2105e4bd38bd3d847266e72d845b4da2c9484f4d70051c3b0fcd7dd1ec6922cfffbcdca3ee2b3aebaf40e83556000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000177c44ddf6c515fd5120913ee14aa6d17c69475dec86ec8ce58f00a0f8e572210b7b9a6320cc066349d3c0dd4667836b83ffac13cce9b609a69b112242aaa000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001d5b561574765b7ca568b58e999d5085db83993567a8a7b01ef2c0c9371ecea94e5a80fbe8ff07fc1c48b1149801644664ff9718c024238c1041d56ad35540000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000024b22b9ad193f25bcec2e2f24004a4a752647f82c192d19c26af70fb84e68253a1f1213ae33ec9fb235add59be01bd57fe3f7cdef02d2c6f14524ac5882a9000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002ddeb68185f8eef2c2739baed005cdd126fd9f6371f78603305b4d3a662022e88a6d69899c0e7c79ec3194b02d822cadfdcf5c16ac38778ad966dd76ea3533f00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039566421e7772aaf7310829a8407414570bd073c4e756783fc722088ffa82ba2ad08c3ec03121b98673df9dc38e2b7d97d43331c5746956d8fc094d4a4c280dc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000047abfd2a6154f55b4fd4a34125091196ccec490b6212c164fb8ea8ab3f92368b584af4e703d6a27e810d7853471b65cfdc93ffe36d183ac8f3b0ba09cdf32110c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005996fc74f9aa32b223c9cc116e4b55fc80275b4e3a9771be3a7252d60f76c42e2e5db220c4cc4b1e2150d66818e23f43d3b8ffdc485e497b309ce88c416fe954c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006ffcbb923814bf5eacbc3f15c9de2b7ba0313221c93d4e2dc90ee78b93547539b9f51ea8f5ff5de5a9a50c021f1acf14c8a73fd35a75dbd9fcc422af51cbe3a9e90000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008bfbea76c619ef3657eb4edb3c55b65a883d7eaa3b8ca1b93b52a16e7829928828726653337f355f140e4f02a6e182d9fad10fc8311352d07bf52b5b263edc9462200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000aefae51477a06b03ede622920b6b23f12a4cde54ca6fca278a2749ca1633f72a328effe8005f02b6d911e2c35099e390798553ba3d5827849af27631efce93b97a840000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000dab99e59958885c4e95fab368e45eced74e015e9fd0bbcb16cb11c3c9bc0f4f4bf32bfe20076c3648f565b7424c05c7497e6a8a8ccae3165c1af13be6bc238a7d9240000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001116805effaeaa73623b7960431d76828d2181b647c4eabddc7dd634bc2b13231eeff6fda8094743db32bf2512df07391bde052d2ffd9bdbf321ad8ae06b2c6d1cf6d000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000155c2076bf9a55103aca57b853e4d4233069e223d9b6256d539d4bc1eb35d7ebe6abf4bd120b9914d1ff6eee5796c90762d586787bfd02d2efea18ed9885f788643483600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ab328946f80ea54497ceda668de092bfc845aacd023aec8a8849eb266034de6e056f1ec568e7f5a067f4aa9ed7c7b493b8ae8169afc4387abe49f28fea7756a7d41a428000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000215ff2b98b6124e95bdc291003158b76fba57158042c9a7ad2a5c65eff842160986cae676c321f30881f1d5468db9a1b8a6da21c41bb546996ddc6f33e5152c51c920d2f00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000029b7ef67ee396e23b2d3335403daee54ba8ecdae0537c119874f37f6bf6529b8be87da01473ea6fcaa26e4a9831280a26d090aa3522a2983fc9538b00de5a77663b6907ab000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003425eb41e9c7c9ac9f88002904d1a9e9e93281198685b15fe92305f46f3e7426ee29d081990e50bbd4b09dd3e3d720cb084b4d4c26b4b3e4fbba86dc115f1153fca43499520000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000412f66126439bc17c76a003346061464637f215fe8271db7e36bc7718b0e1130a9b444a1ff51e4eac9dcc548dccce8fdca5e209f3061e0de3aa9289315b6d5a8fbcd41bfa58000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000517b3f96fd482b1db94480401787997d7c5ee9b7e230e525dc46b94dedd1957cd42155ca7f265e257c53f69b1400233d3cf5a8c6fc7a5915c95372b7db248b133ac0922f8ea00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000065da0f7cbc9a35e52795a0501d697fdcdb76a425dabd1e6f535867a16945fadc0929ab3d1eeff5aedb68f441d9002c0c8c3312f8bb98ef5b3ba84f65d1edadd80970b6bb7247000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007f50935bebc0c35e717b086424c3dfd412544d2f516c660b282e8189c39779930b74160c66abf31a924331524f40370faf3fd7b6ea7f2b320a92633f4669194e0bcce46a4ed7c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009f24b832e6b0f4360dd9ca7d2df4d7c916e9607b25c77f8df23a21ec347d57f7ce511b8f8056efe136d3fda6e31044d39b0fcda4a51ef5fe8d36fc0f18035fa18ec01d84e28dac000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c6ede63fa05d314391503d1c79720dbb5ca3b899ef395f716ec8aa67419cadf5c1e56273606cabd98488fd109bd4560881d3c10dce66b37e3084bb12de043789f27024e61b3112800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f8a95fcf88747d9475a44c6397ce912a33cca6c06b07b74dca7ad5011203d973325ebb103887d6cfe5ab3c54c2c96b8aa248b1514200605dbca5e9d79585456c6f0c2e1fa1fd56e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000136d3b7c36a919cf9930d5f7c7dc23574c0bfd07085c9a5213d198a415684cfcffef669d446a9cc83df160b69f37bc66d4adadda5928078752bcf644d7ae696c78acf39a78a7cac8800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000018488a5b445360437f7d0b75b9d32c2d1f0efc48ca73c0e698c5fecd1ac2603c3feb4044958543fa4d6db8e44705ab8089d91950ef720969276c33d60d9a03c796d8308116d1bd7a90000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001e5aacf2156838545f5c4e532847f73866d2bb5afd10b1203ef77e806172f84b4fe61055bae694f8e0c9271d58c71660ac4f5fa52b4e8bc3714740cb910084b97c8e3ca15c862cd9318000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000025f1582e9ac24669773361e7f259f50680876a31bc54dd684eb55e2079cfb65e23df946b29a03a3718fb70e4aef8dbf8d763378e76222eb44d9910fe7540a5e7dbb1cbc9b3a7b80f7db00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002f6dae3a4172d803d5003a61eef0724820a944be2b6a14c26262b5a89843a3f5acd77985f40848c4df3a4d1ddab712f70d3c057213aaba6160ff553e1290cf61d29e3ebc2091a6135d180000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003b4919c8d1cf8e04ca4048fa6aac8eda28d395edb64499f2fafb6312be548cf3180d57e7710a5af61708e0655164d7b4d08b06ce989568f9b93f2a8d9735033a4745ce6b28b60f98345c8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004a1b603b06437185fcd05b390557b290b3087b6923d5c06fb9ba3bd76de9b02fde10ade14d4cf1b39ccb187ea5be0da204adc8823ebac338278ef530fd024408d9174205f2e3937e41736800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005ca23849c7d44de77c04720746ad9f34dfca9a436ccb308ba828cacd49641c3bd594d959a0a02e2083fdde9e4f2d910a85d93aa2ce6974063172b27d3c42d50b0f5d12876f9c785dd1d03e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000073cac65c39c961615b058e891859070217bd40d447fdfcae9232fd809bbd234acafa0fb008c839a8a4fd5645e2f8f54d274f894b8203d107bdcf5f1c8b538a4dd33457294b83967546444d200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000090bd77f3483bb9b9b1c6f22b5e6f48c29dac910959fd7bda36bfbce0c2ac6c1d7db8939c0afa4812ce3cabd75bb732a071236b9e6284c549ad4336e3ae286ce148016cf39e647c1297d5605c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b4ecd5f01a4aa8281e38aeb6360b1af34517b54bb07cdad0c46fac18f3578724dd26b8830db8da1781cbd6cd32a4ff488d6c4685fb25f69c1894049c99b288199a01c83085fd9b173dcab87300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e2280b6c20dd523225c6da63c38de1b0165da29e9c9c1184f58b971f302d68ee147066a3d127109d623ecc807f4e3f1ab0c7582779ef74431eb905c3c01f2a2000823a3ca77d01dd0d3d668fc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000011ab20e472914a6beaf3890fcb4715a1c1bf50b4643c315e632ee7ce6fc38c329998c804cc570d4c4bace7fa09f21cee15cf92e31586b5153e6674734b026f4a800a2c8cbd15c4254508cc033ac000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001615e91d8f359d06e5b06b53be18db0a322f24e17d4b3db5fbfaa1c20bb46f3f3ffefa05ff6cd09f5e9821f88c6ea4299b43779bdae8625a8e0011901dc30b1d200cb7afec5b352e964aff04096800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001b9b6364f30304489f1c8628ad9f11ccbebaee19dc9e0d237af94a328ea18b0f0ffeb8877f4804c7363e2a76af8a4d3402145582d1a27af1318015f42533cde4680fe59be772027a3bddbec50bc1800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022823c3e2fc3c55ac6e3a7b2d906d63fee69a9a053c5906c59b79cbf3249edd2d3fe66a95f1a05f903cdb5145b6ce08102996ae3860b19ad7de01b712e80c15d8213df02e14e8318cad52e764eb170000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002b22cb4dbbb4b6b1789c919f8f488bcfea04140868b6f487702583eefedc694788fe0053b6e0877744c12259724818a1433fc59c678de018dd58224d7a20f1b4e298d6c399a223defd8a7a13e25dcc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000035eb7e212aa1e45dd6c3b607731aaec3e485190a82e4b1a94c2ee4eabe9383996b3d8068a498a95515f16aefceda1ec9940fb7038171581f14ae2ae0d8a92e221b3f0c74800aacd6bced1898daf53cc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000043665da9754a5d754c74a3894fe15a74dda65f4d239dde139f3a9e256e38647fc60ce082cdbed3aa5b6dc5abc290a67bf913a4c461cdae26d9d9b5990ed379aaa20ecf91a00d580c6c285ebf11b28be8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000543ff513d29cf4d29f91cc6ba3d9b112150ff7206c855598870945aec9c67d9fb79018a3812e8894f2493716b334d01af7588df57a4119b0905022ff528858154a9283760810ae0f8732766ed61f2edb000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000694ff258c744320747763f868cd01d569a53f4e887a6aafea8cb971a7c381d07a5741ecc617a2aba2edb84dc60020421b52eb172d8d1601cb4642bbf272a6e1a9d3724538a14d99368ff140a8ba6fa9120000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000083a3eeeef9153e891953cf68300424ac40e8f222a99055be52fe7ce11b4624498ed1267f79d8b568ba9266137802852a227a5dcf8f05b823e17d36aef0f509a14484ed686c9a0ff8433ed90d2e90b9355c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a48ceaaab75a8e2b5fa8c3423c052dd751232eab53f46b2de7be1c196217ad5bf285701f584ee2c2e936ff9856032674ab18f54372c7262cd9dc845aad324c0995a628c287c093f6540e8f507a34e782b00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000cdb02555653131b63792f412cb06794d256bfa5628f185f961ada31fba9d98b2ef26cc272e629b73a384bf7e6b83f011d5df32944f78efb81053a571587edf0bfb0fb2f329b0b8f3e912332498c221635c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001011c2eaabe7d7e23c577b1177dc817a06ec6f8ebb32de777ba190be7a944fedfaaf07f30f9fb42508c65ef5e0664ec164b56ff3963572ba614688ecdae9e96cef9d39faff41ce730e356bfedbef2a9bc33000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000141633a556e1cddacb6d59d5d5d3a1d888a78b7269ff96155a89f4ee193963e9795ac9efd387a12e4af7f6b3587fe271bde2cbf07bc2cf68f9982b2811a463c82b848879bf12420fd1c2c6fe92eaf542b3fbf0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000191bc08eac9a41517e48b04b4b488a4eaad16e4f047f7b9ab12c72299f87bce3d7b17c6bc8698979ddb5f4602e9fdb0e2d5b7eec9ab3834337fe35f2160d7cba3665aa982ed6d293c63378be37a5b29360faec0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001f62b0b257c0d1a5dddadc5e1e1aace25585c9e2c59f5a815d778eb40769ac1ccd9ddb86ba83ebd8552371783a47d1d1b8b25ea7c160641405fdc36e9b90dbe8c3ff153e3a8c8738b7c056edc58f1f383939a6c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000273b5cdeedb1060f55519375a5a1581aeae73c5b77073121b4d5726109441724010552686924e6ce6a6c4dd648d9c64626def651b1b87d19077d344a427512e2f4feda8dc92fa906e5b06ca936f2e706478810640000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000310a3416a91d47932aa5f8530f09ae21a5a10b7254c8fd6a220acef94b951ced0146a702836e20820507614bdb1037d7b096b3e61e269c5f495c815cd312579bb23e91313b7b93489f1c87d384afa0c7d96a147c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003d4cc11c53649977f54f7667d2cc19aa0f094e4ee9fb3cc4aa8d82b79e7a6428419850c32449a8a28649399ed1d445cd9cbc60dfa5b043771bb3a1b407d6ed829ece357d8a5a781ac6e3a9c865db88f9cfc4999af8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004c9ff163683dbfd5f2a35401c77f201492cba1e2a47a0bf5d530e3658618fd3251fe64f3ed5c12cb27db88068649574103eb79178f1c5454e2a08a2109cca8e34681c2dcecf11621789c943a7f526b3843b5c001b0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005fc7edbc424d2fcb6f4c2902395ee819b77e8a5b4d988ef34a7d1c3ee79f3c7ee67dfe30e8b3177df1d26a0827dbad1144e6575d72e3696a1b48aca94c3fd31c18223394282d5ba9d6c3b9491f27060654a330021b8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000077b9e92b52e07bbe4b1f3342c7b6a220255e2cf220feb2b01d1c634ea1870b9ea01d7dbd22dfdd5d6e47048a31d29855961fed34cf9c43c4a21ad7d39f4fc7e31e2ac0793238b2944c74a79b66f0c787e9cbfc02a25c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000095a8637627989aaddde7001379a44aa82eb5b82ea93e5f5c24637c2249e8ce864824dd2c6b97d4b4c9d8c5acbe473e6afba7e882038354b5caa18dc88723b9dbe5b570977ec6df395f91d18240acf969e43efb034aee800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000bb127c53b17ec1595560c018580d5d523a63263a538df7332d7c5b2adc630227da2e1477867dc9e1fc4ef717edd90e05ba91e2a2846429e33d49f13aa8eca852df22ccbd5e789707b77645e2d0d837c45d4eb9c41da9e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e9d71b689dde71afaab8f01e6e10b4a6c8fbefc8e87174fff8db71f5937bc2b1d0b99995681d3c5a7b62b4dde94f518729365b4b257d345c0c9c6d895327d26796eb7fecb616bcc9a553d75b850e45b574a2683525144a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001244ce242c5560e1b95672c260994e1d07b3aebbb228dd23ff7124e72f85ab35e44e7fffac2248b711a3b621563a325e8f383f21deedc81730fc388eba7f1c7017ca65fe7e39c6bfc0ea8cd326651d722d1cb02426e595b80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000016d601ad376ab91a27ac0f72f8bfa1a449a09a6a9eb3146cff4d6e20fb6716035d621fff972adae4d60ca3a9abc8bef633064eea56a93a1cfd3b46b2691ee38c1dbcff7e1dc8386fb1253007effe64ceb863dc2d309efb22800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001c8b821885456760b197134fb6ef8a0d5c08c105465fd9883f20c9a93a40db8434baa7ff7cf5919e0b8fcc9416baeeb3bfc7e2a4ec5388a43c8a185f03669c6f252c3f5da53a468b9d6e7c09ebfdfe02667cd3387cc6b9eac000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000023ae629ea696c138ddfcd823a4ab6c90b30af14697f7cfea4ee8fc1388d1126541e951ff5c32f6058e73bfb91c69aa60afb9db4e27686acd4bac9e76c440438aee774f350e88d82e84ca1b0c66fd7d83001c08069bf868655e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002c99fb46503c7187157c0e2c8dd647b4dfcdad983df5c3e4e2a33b186b0556fe9263a67f333fb386f210afa7638414f8dba85221b14285809e97c6147550546daa152302522b0e3a25fca1cf80bcdce3c0230a0842f6827eb540000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000037c07a17e44b8de8dadb11b7b14bd9a217c118fe4d7334de1b4c09de85c6acbe36fc901f000fa068ae94db913c651a37129266aa1d9326e0c63db79992a46989149a6bc2e6b5d1c8af7bca4360ec141cb02bcc8a53b4231e6278000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000045b0989ddd5e71631191d6259d9ed00a9db15f3de0d00215a21f0c56273857edc4bbb426c0138882da3a12758b7e60c4d7370054a4f7f098f7cd257ff74d83eb59c106b3a063463adb5abcd439271923dc36bface8a12be5fb130000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000571cbec554b60dbbd5f64baf0506840d451db70d5904029b0aa6cf6bb1066de935eaa13070186aa390c89712ee5df8f60d04c069ce35ecbf35c06edff520e4e630314860887c17c992316c094770df6cd3446f9822c976df79d6a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006ce3ee76a9e3912acb73de9ac6482510966524d0af450341cd5083469d4809638365497c8c1e854c74fabcd7a9f577339045f08441c367ef03308a97f2691e1fbc3d9a78aa9b1dbbf6bdc70b994d174808158b7e2b7bd497584c3c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000881cea14545c75757e50d64177da2e54bbfe6e04db16441240a4a418449a0bbc643e9bdbaf26269f92396c0d9472d50074576ca5523441eac3fcad3def0365a7ab4d0116d541e52af46d38ce7fa05d1a0a1aee5db65ac9bd2e5f4a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000aa242499697392d2dde50bd1d5d0b9e9eafe098611dbd516d0cdcd1e55c08eab7d4e42d29aefb04776c7c710f98f8a40916d47cea6c1526574fbd88d6ac43f119620415c8a925e75b18887021f8874608ca1a9f523f17c2c79f71c70000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d4ad2dbfc3d07787955e4ec64b44e86465bd8be79652ca5c85014065eb30b2565ca1d38741ab9c595479b8d537f36cd0b5c899c25071a6fed23aceb0c5754ed5fba851b3ad36f6131deaa8c2a76a9178afca14726ceddb379874e37a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000109d8792fb4c495697ab5e277de16227d7f2ceee17be77cf3a641907f65fcdeebf3ca48691216836fa998270a85f04804e33ac032e48e10be86c9825cf6d2a28b7a9266209884b397e56552f3514535d6dbbc998f082952057e921c584000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000014c4e977ba1f5bac3d9635b15d59bab1cdef82a99dae15c308fd1f49f3f7c16a6f0bcda83569c244b93fe30cd276c5a061c09703f9db194ee287be2f434874b2e5936ffa8bea5e07ddebea7b02596834c92abbff2ca33a686de36a36e5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000019f623d5a8a732974cfbc31db4b0295e416b635405199b33cb3c671c70f5b1c50acec11242c432d5e78fdbd0071477087a30bcc4f851dfa29b29adbb141a91df9ef84bf92ee4f589d566e519c2efc241fb756afef7cc0902895c44c49de0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002073accb12d0ff3d203ab3e521dc33b5d1c63c2906600200be0b80e38d331e364d827156d3753f8b6173d2c408d994ca98bcebf63666578b41f41929d921365786b65ef77a9e32ec4ac09e6033abb2d27a52c5beb5bf0b432bb355f5c55200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000289097fdd7853f0c684960de6a5340a34637cb3347f80280ed8e611c707fe5c3e0e30dac88528f6e39d0c7750b0ff9fd3eec26f3c3ffed6e12711f744f6983ed6863f6b55945bfa75d70c5f840969f8718e7772e632ece13f6a02b7336a68000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000032b4bdfd4d668ecf825bb91604e810cc17c5be0019f6032128f1f9638c9fdf34d91bd117aa673349c844f9524dd3f87c8ea730b0b4ffe8c9970d67516343e4e8c27cf462af972f9134ccf77650bc4768df2154f9fbfa8198f4483650044fe80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003f61ed7ca0c0328362f2a75b862214ff1db72d80207383e9732e77bc6fc7d7020f62c55d9501001c3a5637a6e148f69bb250fcdce23fe2fbfcd0c125bc14de22f31c317b5b7cfb7582003553e4eb594316e9aa387af921ff315a43e40563dc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004f3a68dbc8f03f243baf513267aa9a3ee524f8e0289064e3cffa15ab8bb9ccc2933b76b4fa41402348ebc590999b34429ee53c141acfdbbafc04f16f2b1a15abafe33dda325c3a52e28042a8de262f93dca414c699b76a7efdb0d4dd06bcd260000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000063090312bb2c4eed4a9b257f019540ce9e6e371832b47e1cc3f89b166ea83ff3380a546238d1902c1b26b6f4c0020153469e8b192183d2a9bb062dcaf5e09b169bdc0d50bef348e79b20535315afbb78d3cd19f84025451ebd1d0a14486c06dc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007bcb43d769f762a89d41eedec1fa91024609c4de3f619da3f4f6c1dc0a524ff0060ce97ac705f43721f064b1f00281a818462ddf69e4c75429c7b93db358c1dc42d310a4eeb01b2181e86827db1baa5708c06076502e96666c644c995a87089000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009abe14cd44753b52c4926a9672793542d78c3615cf3a050cf23472530ce6e3ec079023d978c77144ea6c7dde6c0322121e57b957445df9293439a78d202ef2535387d4ce2a5c21e9e2628231d1e294eccaf07893e43a3c00077d5fbfb128cab3f000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c16d9a0095928a2775b7053c0f1782938d6f439b430886502ec18ee7d0209ce709742ccfd6f94d9625079d560703ea96a5eda7ad1575777381481170683aaee82869ca01b4f32a645afb22be465b3a27fdac96b8dd48cb00095cb7af9d72fd60e400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f1c90080baf72cb15324c68b12dd633870cb148213caa7e43a71f2a1c428c420cbd13803ccb7a0fbae4984ab88c4e53c4f6911985ad2d550619a15cc82495aa232843c82222ff4fd71b9eb6dd7f208b1fd17bc67149afdc00bb3e59b84cfbcb91b400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000012e3b40a0e9b4f7dda7edf82dd794bc068cfdd9a298bd51dd490e6f4a3532f528fec58604bfe5893a99dbe5d66af61e8b634355fe71878aa47a009b3fa2dbb14abf254ba2aabbf23cce2866494dee8ade7c5dab80d9c1bd300ea0df026603abe7621000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000179ca10c9242235d511e976394d79eb08303d500b3eeca6549b520b1cc27fb2733e76e785efdeeb894052df4c05b3a62e3c142b7e0de96d4d9880c20f8b929d9d6eee9e8b556aeecc01b27fdba16a2d961b75166110322c7c124916c2ff8496e13a8d000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001d83c94fb6d2ac34a5663d3c7a0d865ca3c4ca40e0ea7cfe9c2268de3f31f9f100e14a1676bd6a66b9067971f07208fb9cb19365d9163c8a0fea0f2936e774504caaa462e2ac5aa7f021f1fd289c4b8fba2525bf9543eb79b16db5c73bf65bc99892f6000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000024e4bba3a4875741cebfcc8b9890e7f3ccb5fcd119251c3e432b0315cefe786d41199c9c146cc500674817ce6c8e8b3a83ddf83f4f5bcbac93e492f384a151645fd54d7b9b577151ec2a6e7c72c35e73a8ae6f2f7a94e6581dc923390af3f2bbfeb7b300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002e1dea8c8da92d12426fbfae7eb521f0bfe37c055f6e634dd3f5c3db42be1688916003c31987f640811a1dc207b22e0924d5764f2332be97b8ddb7b065c9a5bd77caa0da822d4da667350a1b8f74361092da0afb593a1fee253b6c074db0ef6afe659fb00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039a5652fb1137856d30baf9a1e626a6cefdc5b06b749fc2148f334d2136d9c2ab5b804b3dfe9f3d0a160a532899eb98b6e0ad3e2ebff6e3da715259c7f3c0f2cd5bd491122b8a11001024ca273514394b7908dba2f88a7e9ae8a4709211d2b45bdff079a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000480ebe7b9d58566c87ce9b80a5fb05082bd371c8651c7b299b30020698490335632605e0d7e470c4c9b8ce7f2c0667ee498d88dba6ff49cd10da6f039f0b12f80b2c9b556b66c9540142dfcb10259479e574b128bb6ad1e41a2cd8cb696476172d7ec97fe00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005a126e1a84ae6c07a9c24260cf79c64a36c84e3a7e6399f401fc02883e5b4402bbef87590ddd8cf5fc27021ef70801e9dbf0eb1290bf1c4055110ac486cdd7b60df7c22ac6407ba9019397bdd42ef9985ed1dd72ea45865d20b80efe43bd939cf8de7bdfc4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000709709a125da07099432d2f9035837dcc47a61c91dfc8071027b032a4df215036aeb692f5154f0337b30c2a6b4ca026452ed25d734eee3506a554d75a8814da39175b2b577d09a9341f87dad493ab7fe768654cfa4d6e7f468e612bdd4acf88437161ad7b40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008cbccc096f5088cbf93f87b7442e45d3f598fa3b657ba08d4319c3f4e16e9a4445a6437b25aa2c4059fcf35061fc82fd67a86f4d022a9c2484eaa0d312a1a10c75d31f62d5c4c13812769d189b8965fe1427ea038e0ca1f1831f976d49d836a544dba18da1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000afebff0bcb24aafef78f69a51539d748f2ff38ca3eda88b093e034f219ca40d5570fd459ef14b750707c30247a7ba3bcc1928b2042b5432da6254907d74a094f9347e73b8b35f1861714445ec26bbf7d9931e484718fca6de3e77d489c4e444e961289f109300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000dbe6fecebdedd5beb573440e5a884d1b2fbf06fcce912adcb8d8422ea03cd10aacd3c9706ad9e5248c9b3c2d991a8cabf1f72de8536293f90fae9b49cd1c8ba37819e10a6e036de79cd955767306af5cff7e5da58df3bd095ce15c9ac361d5623b972c6d4b7c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000112e0be826d694b2e62d01511f12a6061fbaec8bc02357593e70e52ba484c054d5808bbcc85905e6dafc20b38ff612fd6ee74f962683b38f7539a421c4063ae8c5620594d09844961840faad40fc85b343f5df50ef170ac4bb419b3c1743a4abaca7cf7889e5ae0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000015798ee2308c39df9fb841a566d74f87a7a9a7aeb02c2d2f8e0d1e768da5f06a0ae0aeabfa6f476091bb28e073f397bccaa1237bb024a07352880d2a3507c9a2f6ba86fa04be55bb9e513958913ba72014f357252adccd75ea12020b1d148dd697d1c356ac5f19200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ad7f29abcaf485787a6520ec08d23699194119a5c37387b71906614310f6c848d98da56f90b1938b629f31890f07dabfd496c5a9c2dc890272a1074c249bc0bb46928b885edeb2a85e587aeb58a90e81a302cee759400d36496828de459b14c3dc6342c5776df5c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000218def416bdb1a6d698fe69270b06c43f5f91600f345069a4df47f993d5347a5b0ff10ecb74ddf86e3b46fdeb52c9d16fc9bc77143393ab430f49491f2dc2b0ea18372e6a76965f5275ee99a62ed352220bc382a12f901083dbc23315d701d9f4d37c1376d54973140000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000029f16b11c6d1e108c3f3e0370cdc8754f3775b8130164840e1719f7f8ca8198f1d3ed527e52157689ca18bd66277c45cbbc2b94d940789613d31b9b66f9335d249e44fa05143bf727136a400fba8826aa8eb463497b7414a4d2b2bfdb4cc25072085b18548a9bcfd500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000346dc5d63886594af4f0d844d013a92a305532617c1bda5119ce075f6fd21ff2e48e8a71de69ad42c3c9eecbfb15b573eab367a0f9096bb98c7e28240b780346dc5d63886594af4f0d844d013a92a305532617c1bda5119ce075f6fd21ff2e48e8a71de69ad42c3c9f00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004189374bc6a7ef9db22d0e5604189374bc6a7ef9db22d0e5604189374bc6a7ef9db22d0e5604189374bc6a7ef9db22d0e5604189374bc6a7ef9db22d0e5604189374bc6a7ef9db22d0e5604189374bc6a7ef9db22d0e5604189374bc6a7ef9db22d0e5604189374bc6c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000051eb851eb851eb851eb851eb851eb851eb851eb851eb851eb851eb851eb851eb851eb851eb851eb851eb851eb851eb851eb851eb851eb851eb851eb851eb851eb851eb851eb851eb851eb851eb851eb851eb851eb851eb851eb851eb851eb851eb851eb851eb851eb854000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666680000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

private def quotientMask : Nat := 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff

/-- Compute all decimal quotients in parallel, subtract adjacent ones to obtain digits,
    and reduce modulo the radix relation to pack them in hexadecimal positions. -/
def bulk128 (x : Nat) :=
  let q := Nat.land (Nat.shiftRight (Nat.mul reciprocals x) 851) quotientMask
  Nat.mod (Nat.sub q (Nat.mul 10 (Nat.shiftRight q 1279))) 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff


set_option maxRecDepth 3000 in
private theorem bulk_ok (v : Nat) (hv : v<M) : bulk128 v = bcd 128 v := by
  let C := tape K 128 coeff
  let H := rep 128 K (U-1)
  let q := Nat.land (Nat.shiftRight (Nat.mul C v) 851) H
  have eq : q = tape K 128 (fun j => v/10^j) := by
    change ((C*v) >>> 851) &&& H = _
    dsimp only [C,H]
    rw [Nat.mul_comm _ v,tape_mul,extract]
    · exact tape_ext _ _ _ (fun j hj => quotient_correct v j hv hj)
    · intro j hj
      obtain ⟨_,_,h⟩ := table_bound ⟨j,hj⟩
      refine ⟨(Nat.mul_le_mul_right _ hv.le).trans_lt h, ?_⟩
      rw [quotient_correct _ _ hv hj]
      exact (Nat.div_le_self _ _).trans_lt (hv.trans (by decide +kernel : M<U))
  have hvv := tape_sub 128 v
  have hq : q - 10*(q >>> 1279) = tape K 128 (fun j => v/10^j%10) := by
    rw [eq,shifted_quotients _ hv,hvv, Nat.add_sub_cancel_right]
  have hmod := dig_mod 128 v
  rw [Nat.ModEq, Nat.mod_eq_of_lt ((bcd_bound _ _).trans (by decide +kernel : 16^128<Z))] at hmod
  have comp : (q-10*(q >>> 1279))%Z = bcd 128 v := hq ▸ hmod
  exact (show bulk128 v=(q-10*(q >>> 1279))%Z by
    unfold bulk128
    have hc : C=reciprocals := by decide +kernel
    have hm : H=quotientMask := by decide +kernel
    show _ = Nat.mod (Nat.sub q (Nat.mul 10 (Nat.shiftRight q 1279))) Z
    dsimp only [q]
    rw [hc,hm]
    rfl).trans comp



def seeds : Nat → Nat → Nat → Nat :=
  Nat.rec (fun _ _ => 0) fun _ prev x f =>
    Nat.add (bulk128 x) (Nat.shiftLeft (prev (Nat.mod (Nat.mul x f) M) f) 516)

private theorem seed_correct (n k g : Nat) :
    seeds n (pow3 k % M) (pow3 g % M) = packed ((line n k g).map pow3) := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih =>
    have e : (pow3 k % M * (pow3 g % M))%M = pow3 (k+g)%M := by
      rw [pow3, pow3, pow3, pow_add, Nat.mul_mod (3^k) (3^g)]
    change bulk128 (pow3 k%M) + (seeds n ((pow3 k%M*(pow3 g%M))%M) (pow3 g%M) <<< 516) = _
    rw [e, ih, Nat.shiftLeft_eq, Nat.mul_comm _ (2^516), bulk_ok (pow3 k%M) (Nat.mod_lt _ (by decide +kernel : 0<M))]
    change bcd 128 (pow3 k%M) + B*_ = bcd 128 (pow3 k) + B*_
    rw [show bcd 128 (pow3 k % M) = _ from bcd_mod 128 (pow3 k)]

def mp : Nat → Nat → Nat :=
  Nat.rec (fun _ => 1) fun _ prev k => (prev (k/2))^2 * (if k%2=0 then 1 else 3) % M

private theorem mp_ok (n k : Nat) (h : k < 2^n) : mp n k = pow3 k % M := by
  induction n generalizing k with
  | zero =>
    have : k=0 := by simpa using h
    subst k
    decide +kernel
  | succ n ih =>
    rw [pow_succ] at h
    change (mp n (k/2))^2 * (if k%2=0 then 1 else 3) % M = 3^k % M
    rw [ih _ (by omega)]
    have e : 3^k = (3^(k/2))^2 * (if k%2=0 then 1 else 3) := by
      by_cases p : k%2=0
      · rw [if_pos p, mul_one, ← pow_mul]; congr 1; omega
      · rw [if_neg p, ← pow_mul, ← pow_succ]; congr 1; omega
    exact ((Nat.mod_modEq _ _).pow 2 |>.mul_right _).trans (congrArg (· % M) e.symm : _)

def spread (n : Nat) := Nat.div (Nat.sub (Nat.shiftLeft 1 (516*n)) 1) (B-1)

private theorem rep_factor (n v : Nat) : rep n B v = rep n B 1 * v := by
  induction n with
  | zero => simp [rep]
  | succ n ih => simp only [rep,ih]; ring

set_option maxRecDepth 3000 in
private theorem rep_geometric (n : Nat) : rep n B 1 * (B-1) + 1 = B^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [rep, pow_succ']
    rw [← ih, add_mul, one_mul, mul_assoc, mul_add, mul_one]
    have : 0 < B := by decide +kernel
    omega

private theorem spread_ok (n : Nat) : spread n = rep n B 1 := by
  change ((1 <<< (516*n))-1)/(B-1) = _
  rw [Nat.shiftLeft_eq, one_mul, pow_mul, ← show B = 2^516 from rfl, ← rep_geometric,
    Nat.add_sub_cancel, Nat.mul_div_cancel _ (by decide +kernel : 0<B-1)]

private theorem aligned (lo z : Nat) : (lo*D) &&& z = (lo &&& (z >>> 512))*D := by
  simp only [D, ← Nat.shiftLeft_eq]
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_and, Nat.testBit_shiftLeft, Nat.testBit_shiftRight]
  by_cases hi : 512 ≤ i
  · simp [hi, show 512+(i-512)=i by omega]
  · simp [hi]

def drive (twice : Bool) (digits body hi : Nat) : Nat → Nat → Nat → Nat :=
  Nat.rec (fun _ a => a) fun _ next x a =>
    let y := step digits body x
    next (if twice then step digits body y else y) (a + (hi &&& (hi - marked digits x)))

private theorem drive_eq (t : Bool) (digits body lo : Nat) (n x a : Nat) :
    drive t digits body (lo*D) n x (a*D) = scan t digits body lo (lo*D) n x a * D := by
  induction n generalizing x a with
  | zero => rfl
  | succ n ih =>
    simp only [drive,scan]
    rw [aligned, ← Nat.add_mul]
    apply ih

/-- A lane checks an arithmetic progression. Adding modulo the lane radix minus one
    adds all lanes, and the tile size bounds the sum strictly below the modulus. -/
def tile (t : Bool) (l w k : Nat) :=
  let mask := spread l
  (drive t (mask*ones) (mask*(D-1)) (mask*D) w
    (seeds l (mp 31 k) (mp 31 (w*stride t))) 0 >>> 512) % (B-1)

private theorem len_line (n k g : Nat) : (line n k g).length = n := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih => simp [line,ih]

private theorem len_cover (n s : Nat) (xs : List Nat) : (cover s n xs).length = n*xs.length := by
  induction n generalizing xs with
  | zero => simp [cover]
  | succ n ih => simp [cover,ih,Nat.succ_mul,Nat.add_comm]

private theorem mem_line (n k g i : Nat) (h : i < n) : k+g*i ∈ line n k g := by
  induction n generalizing k i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero => simp [line]
    | succ i =>
      apply List.mem_cons_of_mem
      simpa [Nat.mul_succ,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using ih (k+g) i (by omega)

private theorem mem_cover (s n k i : Nat) (xs : List Nat) (h : k ∈ xs) (hi : i<n) :
    k+s*i ∈ cover s n xs := by
  induction n generalizing xs k i with
  | zero => omega
  | succ n ih =>
    rw [cover, List.mem_append]
    cases i with
    | zero => simpa using Or.inl h
    | succ i =>
      right
      have h' : k+s ∈ xs.map (·+s) := List.mem_map_of_mem h
      simpa [Nat.mul_succ,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using ih (k+s) i _ h' (by omega)

def domain (t : Bool) (a b : Nat) :=
  (Finset.Ico a b).filter fun k => k%stride t = (if t then 1 else 0) ∧ good k = true

def Bound (t : Bool) (a b c : Nat) := (domain t a b).card ≤ c

private theorem merge {t : Bool} {a b c x y : Nat}
    (h : Bound t a b x) (j : Bound t b c y) : Bound t a c (x+y) := by
  have inc : domain t a c ⊆ domain t a b ∪ domain t b c := by
    intro k hk
    obtain ⟨hi,p⟩ := Finset.mem_filter.mp hk
    obtain ⟨l,r⟩ := Finset.mem_Ico.mp hi
    by_cases hc : k < b
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨l,hc⟩,p⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega,r⟩,p⟩)
  exact (Finset.card_le_card inc).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add h j))

set_option maxRecDepth 3000 in
private theorem certify (t : Bool) (l w k c : Nat) (hk : k<2^31)
    (hw : w*stride t < 2^31) (hs : w*l < B-1)
    (hp : k%stride t = (if t then 1 else 0))
    (ok : tile t l w k = c) : Bound t k (k+w*l*stride t) c := by
  let s := stride t
  let xs := line l k (w*s)
  let all := cover s w xs
  have len : xs.length = l := len_line _ _ _
  have inc : domain t k (k+w*l*s) ⊆ (all.filter good).toFinset := by
    intro j hj
    obtain ⟨hi,phase,gd⟩ := Finset.mem_filter.mp hj
    obtain ⟨lo,up⟩ := Finset.mem_Ico.mp hi
    have pe : j%s=k%s := phase.trans hp.symm
    let v := (j-k)/s
    have hspos : 0<s := by cases t <;> decide
    have ej : j = k+s*v := by
      rw [show s*v=j-k from Nat.mul_div_cancel' ((Nat.modEq_iff_dvd' lo).mp pe.symm)]
      omega
    have vlt : v < w*l := by
      apply Nat.lt_of_mul_lt_mul_left (a:=s)
      rw [Nat.mul_comm s (w*l)]
      omega
    have hwp : w>0 := by cases w <;> simp_all
    have hl : v/w < l := by apply (Nat.div_lt_iff_lt_mul hwp).mpr; rwa [Nat.mul_comm]
    have hx := mem_line l k (w*s) (v/w) hl
    have mem := mem_cover s w _ (v%w) xs hx (Nat.mod_lt _ hwp)
    have eq : k+w*s*(v/w)+s*(v%w) = j := by
      calc
        _ = k+s*(v%w+w*(v/w)) := by ring
        _ = j := by rw [Nat.mod_add_div, ← ej]
    exact List.mem_toFinset.mpr (List.mem_filter.mpr ⟨eq ▸ mem, gd⟩)
  have ca : (domain t k (k+w*l*s)).card ≤ all.countP good := by
    rw [List.countP_eq_length_filter]
    exact (Finset.card_le_card inc).trans (List.toFinset_card_le _)
  have num := scan_sound t w xs 0
  simp only [len,Nat.zero_add] at num
  have eq : tile t l w k = all.countP good := by
    simp only [tile]
    rw [show (0:Nat) = 0*D by simp, drive_eq, Nat.shiftRight_eq_div_pow]
    change (_ * D / D) % (B-1) = _
    rw [Nat.mul_div_cancel _ (by decide +kernel : 0<D)]
    simp only [spread_ok, ← rep_factor]
    rw [mp_ok _ _ hk, mp_ok _ _ hw, seed_correct]
    change _ = all.countP good % (B-1) at num
    rw [num, Nat.mod_eq_of_lt]
    apply lt_of_le_of_lt List.countP_le_length
    simpa [all,len_cover,len] using hs
  exact ca.trans (by omega)

def series (t : Bool) (l w : Nat) : List Nat → Nat → Prop
  | [], _ => True
  | c::cs, k => tile t l w k = c ∧ series t l w cs (k+w*l*stride t)

private theorem series_bound (t : Bool) (l w : Nat) (cs : List Nat) (k : Nat)
    (hw : w*stride t < 2^31) (hs : w*l < B-1)
    (hk : k+cs.length*(w*l*stride t) < 2^31) (hp : k%stride t = (if t then 1 else 0))
    (ok : series t l w cs k) : Bound t k (k+cs.length*(w*l*stride t)) cs.sum := by
  induction cs generalizing k with
  | nil => simp [Bound,domain]
  | cons c cs ih =>
    obtain ⟨head,tail⟩ := ok
    let jump := w*l*stride t
    have up : k+(cs.length+1)*jump < 2^31 := hk
    rw [Nat.add_mul, Nat.one_mul] at up
    have h1 := certify t l w k c (by omega) hw hs hp head
    have ph : (k+jump)%stride t = (if t then 1 else 0) := by
      dsimp [jump]
      rwa [Nat.add_mul_mod_self_right]
    have h2 := ih (k+jump) (by change k+jump+cs.length*jump < _; omega) ph tail
    have out := merge h1 h2
    change Bound t k (k+(cs.length+1)*jump) (c+cs.sum)
    rw [Nat.add_mul, Nat.one_mul, Nat.add_comm (cs.length*jump), ← Nat.add_assoc]
    exact out

private theorem absent_of_digits (d x : Nat) (h : ∀ i < d, x/10^i%10 ≠ 7) : absent d x := by
  induction d generalizing x with
  | zero => rfl
  | succ d ih =>
    change (decide (x%10 ≠ 7) && absent d (x/10)) = true
    rw [Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨by simpa using h 0 (by omega), ih _ ?_⟩
    intro i hi
    simpa only [Nat.div_div_eq_div_mul, pow_succ'] using h (i+1) (by omega)

private theorem finish (t : Bool) (a b c : Nat) (hb : 1000000000 < b)
    (ha : ∀ k : Nat, 40000 ≤ k → k%stride t = (if t then 1 else 0) → a ≤ k)
    (hc : Bound t a b c) :
    ((Finset.Icc 40000 1000000000).filter fun k =>
      k%stride t = (if t then 1 else 0) ∧ ∀ i : Fin 128, 3^k / 10^i.val % 10 ≠ 7).card ≤ c := by
  apply (Finset.card_le_card (t:=domain t a b) ?_).trans hc
  intro k hk
  obtain ⟨hi,phase,ds⟩ := Finset.mem_filter.mp hk
  obtain ⟨lo,up⟩ := Finset.mem_Icc.mp hi
  exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨ha _ lo phase, by omega⟩,phase,
    absent_of_digits _ _ (fun i hi => ds ⟨i,hi⟩)⟩



private def totals0 : List Nat := [
  0,1,0,1,0,0,0,0,0,0,0,0,1,0,1,0,0,0,0,0,0,1,0,0,0,0,2,0,1,0,0,0,0,0,0,0,0,1,1,0,0,0,0,2,0,0,0,0,
  0,1,1,1,0,0,0,2,0,0,0,1,0,0,1,1,0,0,1,0,1,0,1,0,1,2,0,0,0,0,0,1,1,2,1,0,0,0,0,0,0,0,0,0,1,0,0,0,
  0,0,1,1,0,0,0,1,0,0,1,1,0,0,0,0,0,0,0,0,0,2,0,0,0,1,0,1,1,0,2,1,0,0,0,0,0,2,0,1,0,0,1,1,0,0,0,0,
  0,1,1,0,0,4,1,0,2,0,0,1,0,0,0,0,1,0,2,1,0,1,0,2,0,0,1,1,1,0,0,0,0,0,0,0,1,0,1,0,0,1,0,0,0,1,2,1,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,2,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,1,1,0,1,0,0,0,1,0,1,0,
  1,0,2,0,0,0,1,0,0,1,1,0,1,0,1,1,0,0,0,0,0,1,0,0,3,1,0,1,0,0,0,1,2,1,0,4,0,2,0,2,0,1,0,1,1,1,0,1,
  1,0,0,1,0,0,0,0,0,0,0,0,0,2,0,1,0,0,1,1,1,1,0,1,0,1,1,0,0,0,0,0,0,1,0,0,0,0,1,0,1,0,0,0,1,0,0,0,
  0,1,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,1,1,0,0,1,0,0,1,0,0,1,0,1,1,1,1,0,0,1,0,0,1,1,0,0,0,0,0,1,0,0,
  0,0,1,0,0,0,0,1,1,0,0,0,0,0,0,1,1,0,0,0,0,0,0,2,1,0,0,1,0,0,1,0,0,1,0,0,1,0,1,0,0,0,0,0,1,0,1,0,
  0,0,0,0,1,1,0,1,1,0,0,0,0,0,0,0,0,0,0,0,0,1,1,0,1,0,0,1,0,0,0,0,0,1,3,0,0,0,1,1,1,0,0,1,0,1,1,0,
  1,0,0,1,0,0,1,0,1,0,0,0,0,1,0,0,0,1,1,0,0,0,0,0,0,1,0,0,0,0,0,0,0,1,2,1,1,0,1,1,0,0,0,0,0,0,1,1,
  0,0,1,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,1,0,1,1,0,0,0,1,0,1,0,1,0,2,0,0,0,0,1,0,0,0,0,0,0,1,0,
  0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,2,0,1,0,0,0,0,1,0,2,0,0,1,0,0,2,0,0,0,0,0,0,1,0,0,1,0,0,0,
  0,1,0,0,1,0,0,0,1,0,0]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
private theorem checked0 : series true 384 512 totals0 40001 := by
  iterate 635
    refine And.intro ?_ ?_
    · decide +kernel
  trivial

set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
private theorem range0 : Bound true 40001 499424321 227 := by
  exact series_bound true 384 512 totals0 40001 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) checked0

private def totals1 : List Nat := [
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,2,0,1,0,0,1,0,1,0,1,0,1,0,0,0,0,1,1,0,1,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,1,1,0,0,0,0,1,0,0,1,0,0,0,0,0,0,1,0,0,
  0,1,0,0,0,0,1,0,1,3,0,1,0,0,0,1,0,0,0,0,0,0,0,1,0,1,0,0,2,0,0,0,0,0,0,1,0,0,1,0,0,0,0,0,1,1,0,0,
  0,1,0,1,0,0,2,0,0,1,0,0,1,1,0,0,0,1,1,1,1,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,1,0,
  0,0,0,0,0,1,0,0,0,1,0,0,1,0,0,0,0,0,1,0,0,0,0,1,1,0,0,0,0,2,0,0,0,0,0,1,0,0,1,0,0,0,1,0,0,1,0,0,
  0,0,0,0,1,1,0,0,0,0,0,3,1,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,1,0,0,1,0,0,0,0,0,0,1,0,0,0,
  1,1,0,1,1,0,0,0,1,0,0,1,0,0,0,0,1,0,2,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,1,0,0,0,0,0,1,0,2,0,1,0,
  1,0,0,0,1,0,0,1,0,0,1,0,0,0,1,0,0,1,0,1,1,0,0,1,1,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,1,0,1,1,1,1,0,1,
  1,0,0,0,1,0,0,1,0,1,1,1,0,0,0,0,0,0,0,1,1,0,0,0,0,0,1,0,0,1,0,1,0,0,1,0,0,0,0,1,0,1,0,0,0,0,0,0,
  0,1,0,0,0,0,0,0,0,1,1,1,1,0,0,0,0,0,0,0,2,0,1,0,0,1,0,0,1,0,0,1,0,0,0,0,0,0,2,0,0,1,1,0,0,0,1,0,
  1,0,0,0,0,1,0,0,0,0,0,0,0,0,0,1,1,0,0,0,1,1,0,0,0,1,1,1,0,0,1,0,0,0,0,0,0,0,1,0,0,0,1,0,2,0,0,0,
  1,0,1,0,2,0,1,0,2,0,2,0,1,1,0,0,1,2,1,0,1,0,0,1,1,0,0,0,2,0,0,0,0,0,0,2,1,0,1,0,0,0,0,1,0,0,0,0,
  0,1,0,1,1,0,0,0,1,1,0,1,0,0,0,0,1,2,0,1,0,1,0,0,1,1,0,0,1,0,2,2,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,2,1,0,1,0,2,0]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
private theorem checked1 : series true 384 512 totals1 499424321 := by
  iterate 636
    refine And.intro ?_ ?_
    · decide +kernel
  trivial

set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
private theorem range1 : Bound true 499424321 999595073 197 := by
  exact series_bound true 384 512 totals1 499424321 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) checked1

set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
private theorem part2 : Bound true 999595073 999998529 0 :=
  certify true 197 512 999595073 0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
private theorem part3 : Bound true 999998529 1000000001 0 :=
  certify true 1 368 999998529 0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem batch : Bound true 40001 1000000001 424 := (merge range0 (merge range1 (merge part2 part3)))

end DecimalOrbit

theorem OMA.solution : OMA.R_oeis_a131615_R1_H1_R1.H2 := by
  exact DecimalOrbit.finish true 40001 1000000001 424 (by decide) (by intro k lo hp; change k%4 = 1 at hp; omega) DecimalOrbit.batch
