import OMAReductions.R_oeis_a093811_R2_H1_R1
/-! A decimal divisor sieve for A093811
   Credit: @jmillertasirio

Partition the divisors d of n into two classes at 1000. In the first class
we enumerate d directly. In the second we enumerate k = n/d, which is
less than 1000 since n < 10^6. For each k the possible digit products
are obtained ten at a time. Multiplying the packed prefix values by a
fixed pattern appends each possible last digit, including zero.

Within a block we pack consecutive indices into base 2^32. Even if all
1998 contributions occurred in one column, their sum would be less than
2^31. This leaves one bit to test the bound on every column at once.
Adding 22 before the comparison gives the sharp gap, attained at 998.
The general lemmas justify these operations. Only the final finite list
of block checks uses large integer computation in the kernel. -/

namespace DivisorSieve093811
open OMA.S_oeis_a093811 Finset

def top (n : Nat) : Nat :=
 let a := Nat.mod n 10
 let b := Nat.div n 10
 let c := Nat.div n 100
 if Nat.beq b 0 then a else
 if Nat.beq c 0 then Nat.mul a b else Nat.mul (Nat.mul a (Nat.mod b 10)) c

def decade (n : Nat) : Nat :=
  let x := Nat.div n 100
  Nat.mul (top x) (Nat.mul (Nat.mod n 10) (Nat.mod (Nat.div n 10) 10))

def decSeq (w : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | c+1, n => Nat.add (decade n) (Nat.shiftLeft (decSeq w c (Nat.succ n)) w)

def geom (w : Nat) : Nat → Nat
  | 0 => 0
  | i+1 => Nat.add (Nat.shiftLeft i (Nat.mul i w)) (geom w i)

def tile (w n count : Nat) : Nat :=
  let a := Nat.div n 10
  let b := Nat.div (Nat.add (Nat.add n count) 9) 10
  let x := Nat.mul (decSeq (Nat.mul 10 w) (Nat.sub b a) a) (geom w 10)
  Nat.shiftRight x (Nat.mul (Nat.mod n 10) w)

def large (s len k : Nat) : Nat :=
  let n := let q := Nat.div (Nat.sub (Nat.add s k) 1) k; if Nat.ble 1000 q then q else 1000
  let h := Nat.div (Nat.sub (Nat.add (Nat.add s len) k) 1) k
  let offset := Nat.sub (Nat.mul n k) s
  if Nat.ble h n then 0 else Nat.shiftLeft (tile (Nat.mul 32 k) n (Nat.sub h n)) (Nat.mul 32 offset)

def copies (w x c : Nat) : Nat :=
  Nat.mul x (Nat.div (Nat.sub (Nat.shiftLeft 1 (Nat.mul w c)) 1) (Nat.sub (Nat.shiftLeft 1 w) 1))

def small (s len k : Nat) : Nat :=
  let n := Nat.div (Nat.sub (Nat.add s k) 1) k
  let h := Nat.div (Nat.sub (Nat.add (Nat.add s len) k) 1) k
  let offset := Nat.sub (Nat.mul n k) s
  Nat.shiftLeft (copies (Nat.mul 32 k) (top k) (Nat.sub h n)) (Nat.mul 32 offset)

def total (s len : Nat) : Nat → Nat
  | 0 => 0
  | m+1 => Nat.add (total s len m) (Nat.add (small s len (m+1)) (large s len (m+1)))

def valid (s len : Nat) : Bool :=
  Nat.beq (Nat.land (Nat.add (total s len 999) (copies 32 (Nat.sub 2147483670 s) len))
    (copies 32 2147483648 len)) 0



def cell (x i : ℕ) := x / (4294967296 : ℕ)^i % (4294967296 : ℕ)

lemma sh (x k : ℕ) : Nat.shiftLeft x (32 * k) = x * (4294967296 : ℕ)^k := by
  change x <<< (32*k) = _
  rw [Nat.shiftLeft_eq, pow_mul]
  rfl

lemma shR (x k i : ℕ) : cell (Nat.shiftRight x (32*k)) i = cell x (k+i) := by
  change cell (x >>> (32*k)) i = _
  rw [Nat.shiftRight_eq_div_pow, pow_mul, cell, cell, Nat.div_div_eq_div_mul, pow_add]
  rfl

lemma lo {x y k i : ℕ} (hi : i < k) :
    cell (x+y*(4294967296 : ℕ)^k) i = cell x i := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le (show i+1 ≤ k from hi)
  rw [hm, pow_add, pow_succ, show y*((4294967296 : ℕ)^i*(4294967296 : ℕ)*(4294967296 : ℕ)^m)=(4294967296 : ℕ)^i*((4294967296 : ℕ)*(y*(4294967296 : ℕ)^m)) by ring,
      cell, Nat.add_mul_div_left _ _ (by positivity), Nat.add_mul_mod_self_left]
  rfl

lemma high {x y k i : ℕ} (hx : x < (4294967296 : ℕ)^k) (hi : k ≤ i) :
    cell (x+y*(4294967296 : ℕ)^k) i = cell y (i-k) := by
  rw [cell, show (4294967296 : ℕ)^i = (4294967296 : ℕ)^k*(4294967296 : ℕ)^(i-k) by rw [←pow_add, Nat.add_sub_of_le hi],
      ←Nat.div_div_eq_div_mul, Nat.mul_comm y, Nat.add_mul_div_left _ _ (by positivity),
      Nat.div_eq_of_lt hx, zero_add]
  rfl

lemma shifted {k i : ℕ} (x : ℕ) :
    cell (Nat.shiftLeft x (32*k)) i = if k ≤ i then cell x (i-k) else 0 := by
  rw [sh, ←zero_add (x * (4294967296 : ℕ)^k)]
  split
  · exact high (by positivity) ‹_›
  · rw [lo (by omega : i < k)]
    simp [cell]

lemma cell_add (x y i : ℕ) (h : ∀ j ≤ i, cell x j + cell y j < (4294967296 : ℕ)) :
    cell (x+y) i = cell x i + cell y i := by
  have carry : ∀ k ≤ i, x % (4294967296 : ℕ)^k + y % (4294967296 : ℕ)^k < (4294967296 : ℕ)^k := by
    intro k hk
    induction k with
    | zero => simp [Nat.mod_one]
    | succ k ih =>
      have ih' := ih (by omega)
      rw [pow_succ, Nat.mod_mul, Nat.mod_mul (x:=y)]
      change x % (4294967296 : ℕ)^k + (4294967296 : ℕ)^k * cell x k + (y % (4294967296 : ℕ)^k + (4294967296 : ℕ)^k * cell y k) < (4294967296 : ℕ)^k * (4294967296 : ℕ)
      have b := Nat.mul_le_mul_left ((4294967296 : ℕ)^k) (show cell x k + cell y k + 1 ≤ (4294967296 : ℕ) from h k (by omega))
      rw [Nat.mul_add,Nat.mul_add,Nat.mul_one] at b
      omega
  rw [cell, Nat.add_div (by positivity), if_neg (by have := carry i le_rfl;omega), add_zero,
      Nat.add_mod]
  exact Nat.mod_eq_of_lt (h i le_rfl)

lemma bound_append {x y m n : ℕ} (hx : x < (4294967296 : ℕ)^m) (hy : y < (4294967296 : ℕ)^n) :
    x + y * (4294967296 : ℕ)^m < (4294967296 : ℕ)^(m+n) := by
  rw [pow_add, Nat.mul_comm y]
  have b := Nat.mul_le_mul_left ((4294967296 : ℕ)^m) (show y+1 ≤ (4294967296 : ℕ)^n from hy)
  rw [Nat.mul_succ] at b
  omega

def prod (n : ℕ) := (Nat.digits 10 n).prod

lemma dig {n : ℕ} (h : 0 < n) : prod n = (n%10)*prod (n/10) := by
  simp [prod,Nat.digits_def' (by decide : 1 < 10) h]

lemma top_ok (n : ℕ) (hp : 0 < n) (hl : n < 1000) : top n = prod n := by
  change (if Nat.beq (n/10) 0 then n%10 else if Nat.beq (n/100) 0 then n%10*(n/10)
    else n%10*(n/10%10)*(n/100)) = _
  simp only [Nat.beq_eq]
  rw [dig hp]
  split
  · rename_i h
    simp [h,prod]
  · rw [dig (show 0 < n/10 by omega), Nat.div_div_eq_div_mul, show 10*10=100 by rfl]
    split
    · rename_i h
      rw [show n/10%10=n/10 by omega, h]
      simp [prod]
    · rw [dig (show 0 < n/100 by omega)]
      rw [show n/100%10=n/100 by omega,show n/100/10=0 by omega]
      simp [prod, mul_assoc]

lemma decade_ok {n : ℕ} (hp : 100 ≤ n) (hl : n < 100000) :
    decade n = prod n := by
  change top (n/100) * (n%10*(n/10%10)) = _
  rw [dig (show 0 < n by omega), dig (show 0 < n/10 by omega), Nat.div_div_eq_div_mul,
      top_ok _ (by omega) (by omega)]
  ring

lemma prod_lt (n : ℕ) (hp : 0 < n) : prod n ≤ n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [dig hp]
    by_cases e : n/10=0
    · simp [e,prod,Nat.mod_eq_of_lt (by omega : n<10)]
    · have b := Nat.mul_le_mul (show n%10 ≤ 10 by omega)
        (ih (n/10) (Nat.div_lt_self hp (by decide)) (by omega))
      omega


/-- Consecutive values are separated by k columns. -/
def Seq (x k c : ℕ) (f : ℕ → ℕ) : Prop :=
  ∀ j < c, ∀ t < k, cell x (j*k+t) = if t = 0 then f j else 0

lemma cell_single {x : ℕ} (hx : x < (4294967296 : ℕ)) (i : ℕ) :
    cell x i = if i = 0 then x else 0 := by
  by_cases e : i = 0
  · simp [e,cell,Nat.mod_eq_of_lt hx]
  · have h : x < (4294967296 : ℕ)^i := hx.trans_le (by simpa using Nat.pow_le_pow_right (show 0 < (4294967296 : ℕ) by decide) (show 1 ≤ i by omega))
    simp [e,cell,Nat.div_eq_of_lt h]

lemma seq_bound {x k c M i : ℕ} {f : ℕ → ℕ} (hx : Seq x k c f)
    (hk : 0 < k) (hi : i < c*k) (hf : ∀ j < c, f j < M) :
    cell x i < M := by
  have hj := (Nat.div_lt_iff_lt_mul hk).mpr hi
  have v := hx _ hj _ (Nat.mod_lt i hk)
  rw [Nat.mul_comm, Nat.div_add_mod] at v
  rw [v]
  specialize hf _ hj
  split <;> omega

lemma geom_ok {x k c : ℕ} (hk : 0 < k) (hx : x < 100000) (hc : c ≤ 10) :
    x * geom (32*k) c < (4294967296 : ℕ)^(c*k) ∧
    Seq (x * geom (32*k) c) k c (fun j => x*j) := by
  induction c with
  | zero =>
    constructor
    · simp [geom]
    · intro j hj; omega
  | succ c ih =>
    obtain ⟨hb,hs⟩ := ih (by omega)
    have hx' : x*c < (4294967296 : ℕ) := by
      have := Nat.mul_le_mul_left x (show c ≤ 9 by omega)
      omega
    have e : x * geom (32*k) (c+1) =
        x * geom (32*k) c + x*c * (4294967296 : ℕ)^(c*k) := by
      change x * (Nat.shiftLeft c (c*(32*k)) + geom (32*k) c) = _
      rw [show c*(32*k)=32*(c*k) by ring, sh]; ring
    rw [e]
    constructor
    · rw [Nat.succ_mul c k]
      exact bound_append hb (hx'.trans_le (by simpa using Nat.pow_le_pow_right (show 0 < (4294967296 : ℕ) by decide) hk))
    · intro j hj t ht
      by_cases h : j = c
      · subst j
        rw [high hb (by omega), Nat.add_sub_cancel_left, cell_single hx']
      · have lt : j*k+t < c*k := by
          have b := Nat.mul_le_mul_right k (show j+1 ≤ c by omega)
          rw [Nat.succ_mul] at b
          omega
        rw [lo lt]
        exact hs j (by omega) t ht

def rows (k a c : ℕ) := decSeq (10*(32*k)) c a * geom (32*k) 10

lemma rows_ok {k a c : ℕ} (hk : 0 < k) (ha : 100 ≤ a) (hc : a+c ≤ 100000) :
    Seq (rows k a c) k (10*c) (fun j => prod (10*a+j)) := by
  induction c generalizing a with
  | zero => intro j hj; omega
  | succ c ih =>
    have hd := decade_ok ha (show a < 100000 by omega)
    have hu : decade a < 100000 := hd ▸ (prod_lt _ (by omega : 0 < a)).trans_lt (by omega)
    obtain ⟨hb, hs⟩ := geom_ok hk hu (le_refl 10)
    have e : rows k a (c+1) =
        decade a * geom (32*k) 10 + rows k (a+1) c * (4294967296 : ℕ)^(10*k) := by
      unfold rows
      change (decade a + Nat.shiftLeft (decSeq (10*(32*k)) c (a+1)) (10*(32*k))) *
        geom (32*k) 10 = _
      rw [show 10*(32*k)=32*(10*k) by ring, sh]
      ring
    rw [e]
    intro j hj t ht
    by_cases h : j < 10
    · have lt : j*k+t < 10*k := by
        have b := Nat.mul_le_mul_right k (show j+1 ≤ 10 by omega)
        rw [Nat.succ_mul] at b
        omega
      rw [lo lt,hs j h t ht,hd]
      dsimp only
      rw [dig (show 0 < 10*a+j by omega),
        show (10*a+j)%10=j by omega,show (10*a+j)/10=a by omega,Nat.mul_comm (prod a)]
    · have b := Nat.mul_le_mul_right k (show 10 ≤ j by omega)
      rw [high hb (by omega : 10*k ≤ j*k+t), show j*k+t-10*k=(j-10)*k+t by
        rw [Nat.sub_mul];omega]
      have v := ih (a:=a+1) (by omega) (by omega) (j-10) (by omega) t ht
      dsimp only at v
      rw [show 10*(a+1)+(j-10)=10*a+j by omega] at v
      exact v

lemma tile_ok {k n c : ℕ} (hk : 0 < k) (hn : 1000 ≤ n) (hc : n+c ≤ 1000000) :
    Seq (tile (32*k) n c) k c (fun j => prod (n+j)) := by
  intro j hj t ht
  change cell (Nat.shiftRight
    (rows k (n/10) ((n+c+9)/10-n/10)) ((n%10)*(32*k))) _ = _
  rw [show (n%10)*(32*k)=32*((n%10)*k) by ring, shR,
    show n%10*k+(j*k+t)=(n%10+j)*k+t by ring]
  have v := rows_ok (a:=n/10) (c:=(n+c+9)/10-n/10) hk (by omega) (by omega)
    (n%10+j) (by omega) t ht
  dsimp only at v
  rw [show 10*(n/10)+(n%10+j)=n+j by omega] at v
  exact v


lemma copies_ok {x k : ℕ} (hk : 0 < k) (hx : x < (4294967296 : ℕ)) (c : ℕ) :
    Seq (copies (32*k) x c) k c (fun _ => x) := by
  let z := (4294967296 : ℕ)^k
  have hz : 1 < z := Nat.one_lt_pow hk.ne' (by decide)
  have formula (m : ℕ) : copies (32*k) x m = x * ∑ i ∈ range m, z^i := by
    change x * ((Nat.shiftLeft 1 (32*k*m) - 1)/(Nat.shiftLeft 1 (32*k)-1)) = _
    rw [Nat.mul_assoc, sh, sh, one_mul, one_mul, pow_mul]
    have hm := (geom_sum_mul_of_one_le (show 1 ≤ z by omega) m).symm
    change x * ((z^m-1)/(z-1)) = _
    rw [hm, Nat.mul_div_cancel _ (by omega)]
  induction c with
  | zero => intro j hj; omega
  | succ c ih =>
    have e : copies (32*k) x (c+1) = x + copies (32*k) x c * (4294967296 : ℕ)^k := by
      rw [formula,formula,sum_range_succ']
      simp_rw [pow_succ]
      rw [←sum_mul]
      change x * ((∑ i ∈ range c, z ^ i) * z + 1) = x + x * (∑ i ∈ range c, z^i) * z
      ring
    have hu : x < (4294967296 : ℕ)^k := hx.trans_le (by simpa using Nat.pow_le_pow_right (show 0 < (4294967296 : ℕ) by decide) hk)
    rw [e]
    intro j hj t ht
    cases j with
    | zero =>
      rw [Nat.zero_mul,zero_add,lo ht,cell_single hx]
    | succ j =>
      rw [Nat.succ_mul j k, high hu (by omega : k ≤ j*k+k+t),
        show j*k+k+t-k=j*k+t by omega]
      exact ih j (by omega) t ht

def up (s k : ℕ) := (s+k-1)/k

lemma up_le {s t k : ℕ} (hk : 0 < k) : up s k ≤ t ↔ s ≤ t*k := by
  have h := Nat.div_lt_iff_lt_mul (x:=s+k-1) (y:=t+1) hk
  rw [Nat.succ_mul] at h
  unfold up
  omega

lemma up_first (s : ℕ) {k : ℕ} (hk : 0 < k) : s ≤ up s k * k :=
  (up_le hk).mp le_rfl

lemma up_before {s t k : ℕ} (hk : 0 < k) : t < up s k ↔ t*k < s :=
  lt_iff_lt_of_le_iff_le (up_le hk)

lemma range_bound {x s len k a : ℕ} {f : ℕ → ℕ} (hk : 0 < k)
    (hs : s ≤ a*k) (h : Seq x k (up (s+len) k - a) f)
    (hu : ∀ j < up (s+len) k - a, f j < 1000000) (i : ℕ) (hi : i < len) :
    cell (Nat.shiftLeft x (32*(a*k-s))) i < 1000000 := by
  rw [shifted]
  split
  · apply seq_bound h hk _ hu
    rw [Nat.sub_mul]
    have := up_first (s+len) hk
    omega
  · decide

lemma range_value {x s len k a t : ℕ} {f : ℕ → ℕ} (hk : 0 < k)
    (hs : s ≤ a*k) (h : Seq x k (up (s+len) k - a) f)
    (ht : a ≤ t) (i : ℕ) (hi : i < len) (he : s+i=t*k) :
    cell (Nat.shiftLeft x (32*(a*k-s))) i = f (t-a) := by
  have hlt := (up_before (s:=s+len) (t:=t) hk).mpr (by omega)
  have b := Nat.mul_le_mul_right k ht
  rw [shifted, if_pos (by omega), show i-(a*k-s)=(t-a)*k+0 by rw [Nat.sub_mul];omega,
    h (t-a) (by omega) 0 hk,if_pos rfl]


lemma small_spec {s len k : ℕ} (hk : 0 < k) (ku : k < 1000) (i : ℕ) (hi : i < len) :
    cell (small s len k) i < 1000000 ∧ (k ∣ s+i → cell (small s len k) i = prod k) := by
  have hu : top k < 1000 := by rw [top_ok k hk ku];exact (prod_lt k hk).trans_lt ku
  let a := up s k
  have hc := copies_ok hk (show top k < (4294967296 : ℕ) by omega) (up (s+len) k - a)
  have hs := up_first s hk
  constructor
  · exact range_bound hk hs hc (by intros;omega) i hi
  · intro hd
    have he := (Nat.div_mul_cancel hd).symm
    have le : a ≤ (s+i)/k := (up_le hk).mpr (by omega)
    exact (range_value hk hs hc le i hi he).trans (top_ok k hk ku)

lemma large_spec {s len k : ℕ} (hsz : s+len ≤ 1000000) (hk : 0 < k) (i : ℕ) (hi : i < len) :
    cell (large s len k) i < 1000000 ∧
    (∀ t, 1000 ≤ t → s+i = t*k → cell (large s len k) i = prod t) := by
  let a := max 1000 (up s k)
  let u := up (s+len) k
  have hs : s ≤ a*k := (up_le hk).mp (le_max_right _ _)
  have ha : 1000 ≤ a := le_max_left _ _
  have hu : u ≤ 1000000 :=
    (up_le hk).mpr (hsz.trans (Nat.le_mul_of_pos_right _ hk))
  have eq : large s len k =
      if u ≤ a then 0 else Nat.shiftLeft (tile (32*k) a (u-a)) (32*(a*k-s)) := by
    change (let n := if Nat.ble 1000 (up s k) then up s k else 1000
            if Nat.ble u n then 0 else Nat.shiftLeft (tile (32*k) n (u-n)) (32*(n*k-s))) = _
    simp only [Nat.ble_eq, a, max_def]
  rw [eq]
  have bounds (t : ℕ) (ht : 1000 ≤ t) (he : s+i = t*k) : a ≤ t ∧ t < u :=
    ⟨max_le ht ((up_le hk).mpr (by omega)), (up_before hk).mpr (by omega)⟩
  split
  · constructor
    · simp [cell]
    · intro t ht he
      have := bounds t ht he
      omega
  · have ht := tile_ok (k:=k) (n:=a) (c:=u-a) hk ha (by omega)
    constructor
    · apply range_bound hk hs ht _ i hi
      intro j hj
      change j < u-a at hj
      exact (prod_lt (a+j) (by omega)).trans_lt (by omega)
    · intro t hb he
      obtain ⟨hl,_⟩ := bounds t hb he
      have v := range_value hk hs ht hl i hi he
      simpa only [Nat.add_sub_of_le hl] using v

lemma total_spec {s len m : ℕ} (hsz : s+len ≤ 1000000) (hm : m ≤ 999)
    (i : ℕ) (hi : i < len) :
    cell (total s len m) i ≤ 2000000*m ∧
    cell (total s len m) i = (∑ j ∈ range m, cell (small s len (j+1)) i) +
      (∑ j ∈ range m, cell (large s len (j+1)) i) := by
  induction m generalizing i with
  | zero => simp [total,cell]
  | succ m ih =>
    have h (j : ℕ) (hj : j < len) :
        cell (small s len (m+1)) j + cell (large s len (m+1)) j < 2000000 := by
      have := (small_spec (s:=s) (k:=m+1) (by omega) (by omega) j hj).1
      have := (large_spec (k:=m+1) hsz (by omega) j hj).1
      omega
    have inner (j : ℕ) (hj : j < len) := cell_add (small s len (m+1)) (large s len (m+1)) j
      (fun l hl => (h l (by omega)).trans (by decide))
    change cell (total s len m + (small s len (m+1) + large s len (m+1))) i ≤ _ ∧
      cell (total s len m + (small s len (m+1) + large s len (m+1))) i = _
    rw [cell_add, inner i hi, sum_range_succ,sum_range_succ]
    · have v := ih (by omega) i hi
      have := h i hi
      constructor <;> omega
    · intro j hj
      have := (ih (by omega) j (by omega)).1
      rw [inner j (by omega)]
      have := h j (by omega)
      omega


/-- Each input divisor has a distinct place in one of the two sums. -/
lemma mapped (D : Finset ℕ) (f g : ℕ → ℕ)
    (ok : ∀ d ∈ D, 0 < g d ∧ g d < 1000 ∧ f (g d - 1) = prod d)
    (inj : Set.InjOn g D) :
    ∑ d ∈ D, prod d ≤ ∑ j ∈ range 999, f j := by
  let u (d : ℕ) := g d - 1
  have sub : D.image u ⊆ range 999 := by
    intro j hj
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hj
    apply mem_range.mpr
    have := ok d hd
    unfold u
    omega
  have h : Set.InjOn u D := by
    intro x hx y hy e
    have := ok x hx
    have := ok y hy
    apply inj hx hy
    unfold u at e
    omega
  refine le_trans ?_ (sum_le_sum_of_subset (f:=f) sub)
  rw [sum_image h]
  exact le_of_eq (sum_congr rfl (fun d hd => (ok d hd).2.2.symm))

lemma covers {s len : ℕ} (hp : 0 < s) (hsz : s+len ≤ 1000000) (i : ℕ) (hi : i < len) :
    digitProductSum (s+i) ≤ cell (total s len 999) i := by
  rw [(total_spec hsz (le_refl 999) i hi).2]
  change ∑ d ∈ (s+i).divisors, prod d ≤ _
  rw [←sum_filter_add_sum_filter_not (s+i).divisors (fun d => d<1000)]
  apply Nat.add_le_add
  · apply mapped _ _ (fun x => x)
    · intro d hd
      obtain ⟨hd,hl⟩ := mem_filter.mp hd
      have hv := (Nat.mem_divisors.mp hd).1
      have pos := Nat.pos_of_dvd_of_pos hv (by omega)
      refine ⟨pos,hl,?_⟩
      rw [Nat.sub_add_cancel pos]
      exact (small_spec pos hl i hi).2 hv
    · exact fun _ _ _ _ e => e
  · apply mapped _ _ (fun x => (s+i)/x)
    · intro d hd
      obtain ⟨hd,hl⟩ := mem_filter.mp hd
      have hv := (Nat.mem_divisors.mp hd).1
      have pos := Nat.div_pos (Nat.le_of_dvd (by omega) hv) (by omega)
      have lt : (s+i)/d < 1000 := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega)
      refine ⟨pos,lt,?_⟩
      rw [Nat.sub_add_cancel pos]
      exact (large_spec hsz pos i hi).2 d (by omega) (Nat.mul_div_cancel' hv).symm
    · intro x hx y hy e
      have hx' := (Nat.mem_divisors.mp (mem_filter.mp hx).1).1
      have hy' := (Nat.mem_divisors.mp (mem_filter.mp hy).1).1
      have h := congrArg (fun d => (s+i)/d) e
      exact (Nat.div_div_self hx' (by omega)).symm.trans (h.trans (Nat.div_div_self hy' (by omega)))

lemma bit_cell (x i : ℕ) : x.testBit (32*i+31) = (cell x i).testBit 31 := by
  have h : cell x i = (x >>> (32*i)) % 2^32 := by
    rw [Nat.shiftRight_eq_div_pow,pow_mul,cell];rfl
  rw [h,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight]
  rfl

lemma mask_cell {len x i : ℕ} (h : x < (4294967296 : ℕ)) (hi : i < len) :
    cell (copies 32 x len) i = x := by
  simpa using copies_ok (k:=1) (by decide) h len i hi 0 (by decide)

def Good (a b : ℕ) : Prop := ∀ n, a ≤ n → n < b → digitProductSum n + 22 < n

lemma block (s len : ℕ) (hp : 0 < s) (hsz : s+len ≤ 1000000)
    (ok : valid s len = true) : Good s (s+len) := by
  intro n hlo hhi
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le hlo
  have hi : i < len := by omega
  have coeff := covers hp hsz i hi
  let a := total s len 999
  let b := copies 32 ((2147483670 : ℕ)-s) len
  let mask := copies 32 (2147483648 : ℕ) len
  have hz : (a+b) &&& mask = 0 := Nat.eq_of_beq_eq_true ok
  have low := congrArg (fun x : ℕ => x.testBit (32*i+31)) hz
  simp only [Nat.zero_testBit] at low
  have mask_eq : cell mask i = (2147483648 : ℕ) := mask_cell (by decide) hi
  rw [Nat.testBit_and,bit_cell,bit_cell,mask_eq,show ((2147483648 : ℕ)).testBit 31 = true by decide,
    Bool.and_true] at low
  have val (j : ℕ) (hj : j ≤ i) : cell a j + cell b j < (4294967296 : ℕ) := by
    have t : cell a j ≤ 2000000*999 := (total_spec hsz (le_refl 999) j (by omega)).1
    have m : cell b j = (2147483670 : ℕ)-s := mask_cell (by omega) (by omega)
    omega
  rw [cell_add a b i val,show cell b i = (2147483670 : ℕ)-s from mask_cell (by omega) hi,
      Nat.testBit_eq_decide_div_mod_eq,decide_eq_false_iff_not] at low
  have e : cell b i = (2147483670 : ℕ)-s := mask_cell (by omega) hi
  have u := val i le_rfl
  change digitProductSum (s+i) ≤ cell a i at coeff
  norm_num at low
  omega

lemma cat {a b c : ℕ} (x : Good a b) (y : Good b c) : Good a c := by
  intro n h g
  rcases lt_or_ge n b with l | l
  · exact x n h l
  · exact y n l g

/- The first excluded value does exceed its index. -/
set_option maxHeartbeats 0 in
lemma boundary : digitProductSum 798 = 933 := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem b0 : Good 799 888 :=
  block 799 89 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem b1 : Good 888 988 :=
  block 888 100 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem b2 : Good 988 998 :=
  block 988 10 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem b3 : Good 998 1584 :=
  block 998 586 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem b4 : Good 1584 1998 :=
  block 1584 414 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem b5 : Good 1998 2988 :=
  block 1998 990 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem b6 : Good 2988 3996 :=
  block 2988 1008 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem b7 : Good 3996 4998 :=
  block 3996 1002 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem b8 : Good 4998 5988 :=
  block 4998 990 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem b9 : Good 5988 7996 :=
  block 5988 2008 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem b10 : Good 7996 9996 :=
  block 7996 2000 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem b11 : Good 9996 15996 :=
  block 9996 6000 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem b12 : Good 15996 22996 :=
  block 15996 7000 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem b13 : Good 22996 29988 :=
  block 22996 6992 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem b14 : Good 29988 36988 :=
  block 29988 7000 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem b15 : Good 36988 43988 :=
  block 36988 7000 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem b16 : Good 43988 50988 :=
  block 43988 7000 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem b17 : Good 50988 57988 :=
  block 50988 7000 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem b18 : Good 57988 64988 :=
  block 57988 7000 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem b19 : Good 64988 71988 :=
  block 64988 7000 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem b20 : Good 71988 78988 :=
  block 71988 7000 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem b21 : Good 78988 85988 :=
  block 78988 7000 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem b22 : Good 85988 92988 :=
  block 85988 7000 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem b23 : Good 92988 99988 :=
  block 92988 7000 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem b24 : Good 99988 106988 :=
  block 99988 7000 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem b25 : Good 106988 113988 :=
  block 106988 7000 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem b26 : Good 113988 120988 :=
  block 113988 7000 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem b27 : Good 120988 127988 :=
  block 120988 7000 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem b28 : Good 127988 134988 :=
  block 127988 7000 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem b29 : Good 134988 141988 :=
  block 134988 7000 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem b30 : Good 141988 148988 :=
  block 141988 7000 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem b31 : Good 148988 155988 :=
  block 148988 7000 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem b32 : Good 155988 162988 :=
  block 155988 7000 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem b33 : Good 162988 169988 :=
  block 162988 7000 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem b34 : Good 169988 176988 :=
  block 169988 7000 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem b35 : Good 176988 183988 :=
  block 176988 7000 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem b36 : Good 183988 190988 :=
  block 183988 7000 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem b37 : Good 190988 197988 :=
  block 190988 7000 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem b38 : Good 197988 204988 :=
  block 197988 7000 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem b39 : Good 204988 211988 :=
  block 204988 7000 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem b40 : Good 211988 218988 :=
  block 211988 7000 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem b41 : Good 218988 225988 :=
  block 218988 7000 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem b42 : Good 225988 232988 :=
  block 225988 7000 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem b43 : Good 232988 239988 :=
  block 232988 7000 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem b44 : Good 239988 246988 :=
  block 239988 7000 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem b45 : Good 246988 253988 :=
  block 246988 7000 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem b46 : Good 253988 260988 :=
  block 253988 7000 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem b47 : Good 260988 267988 :=
  block 260988 7000 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem b48 : Good 267988 274988 :=
  block 267988 7000 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem b49 : Good 274988 281988 :=
  block 274988 7000 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem b50 : Good 281988 288988 :=
  block 281988 7000 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem b51 : Good 288988 295988 :=
  block 288988 7000 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem b52 : Good 295988 302988 :=
  block 295988 7000 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem b53 : Good 302988 309988 :=
  block 302988 7000 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem b54 : Good 309988 316988 :=
  block 309988 7000 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem b55 : Good 316988 323988 :=
  block 316988 7000 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem b56 : Good 323988 330988 :=
  block 323988 7000 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem b57 : Good 330988 337988 :=
  block 330988 7000 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem b58 : Good 337988 344988 :=
  block 337988 7000 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem b59 : Good 344988 351988 :=
  block 344988 7000 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem b60 : Good 351988 358988 :=
  block 351988 7000 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem b61 : Good 358988 365988 :=
  block 358988 7000 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem b62 : Good 365988 372988 :=
  block 365988 7000 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem b63 : Good 372988 379988 :=
  block 372988 7000 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem b64 : Good 379988 386988 :=
  block 379988 7000 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem b65 : Good 386988 393988 :=
  block 386988 7000 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem b66 : Good 393988 400988 :=
  block 393988 7000 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem b67 : Good 400988 407988 :=
  block 400988 7000 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem b68 : Good 407988 414988 :=
  block 407988 7000 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem b69 : Good 414988 421988 :=
  block 414988 7000 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem b70 : Good 421988 428988 :=
  block 421988 7000 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem b71 : Good 428988 435988 :=
  block 428988 7000 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem b72 : Good 435988 442988 :=
  block 435988 7000 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem b73 : Good 442988 449988 :=
  block 442988 7000 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem b74 : Good 449988 456988 :=
  block 449988 7000 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem b75 : Good 456988 463988 :=
  block 456988 7000 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem b76 : Good 463988 470988 :=
  block 463988 7000 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem b77 : Good 470988 477988 :=
  block 470988 7000 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem b78 : Good 477988 484988 :=
  block 477988 7000 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem b79 : Good 484988 491988 :=
  block 484988 7000 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem b80 : Good 491988 498988 :=
  block 491988 7000 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem b81 : Good 498988 505988 :=
  block 498988 7000 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem b82 : Good 505988 512988 :=
  block 505988 7000 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem b83 : Good 512988 519988 :=
  block 512988 7000 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem b84 : Good 519988 526988 :=
  block 519988 7000 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem b85 : Good 526988 533988 :=
  block 526988 7000 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem b86 : Good 533988 540988 :=
  block 533988 7000 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem b87 : Good 540988 547988 :=
  block 540988 7000 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem b88 : Good 547988 554988 :=
  block 547988 7000 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem b89 : Good 554988 561988 :=
  block 554988 7000 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem b90 : Good 561988 568988 :=
  block 561988 7000 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem b91 : Good 568988 575988 :=
  block 568988 7000 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem b92 : Good 575988 582988 :=
  block 575988 7000 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem b93 : Good 582988 589988 :=
  block 582988 7000 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem b94 : Good 589988 596988 :=
  block 589988 7000 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem b95 : Good 596988 603988 :=
  block 596988 7000 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem b96 : Good 603988 610988 :=
  block 603988 7000 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem b97 : Good 610988 617988 :=
  block 610988 7000 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem b98 : Good 617988 624988 :=
  block 617988 7000 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem b99 : Good 624988 631988 :=
  block 624988 7000 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem b100 : Good 631988 638988 :=
  block 631988 7000 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem b101 : Good 638988 645988 :=
  block 638988 7000 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem b102 : Good 645988 652988 :=
  block 645988 7000 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem b103 : Good 652988 659988 :=
  block 652988 7000 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem b104 : Good 659988 666988 :=
  block 659988 7000 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem b105 : Good 666988 673988 :=
  block 666988 7000 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem b106 : Good 673988 680988 :=
  block 673988 7000 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem b107 : Good 680988 687988 :=
  block 680988 7000 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem b108 : Good 687988 694988 :=
  block 687988 7000 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem b109 : Good 694988 701988 :=
  block 694988 7000 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem b110 : Good 701988 708988 :=
  block 701988 7000 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem b111 : Good 708988 715988 :=
  block 708988 7000 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem b112 : Good 715988 722988 :=
  block 715988 7000 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem b113 : Good 722988 729988 :=
  block 722988 7000 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem b114 : Good 729988 736988 :=
  block 729988 7000 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem b115 : Good 736988 743988 :=
  block 736988 7000 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem b116 : Good 743988 750988 :=
  block 743988 7000 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem b117 : Good 750988 757988 :=
  block 750988 7000 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem b118 : Good 757988 764988 :=
  block 757988 7000 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem b119 : Good 764988 771988 :=
  block 764988 7000 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem b120 : Good 771988 778988 :=
  block 771988 7000 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem b121 : Good 778988 785988 :=
  block 778988 7000 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem b122 : Good 785988 792988 :=
  block 785988 7000 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem b123 : Good 792988 799988 :=
  block 792988 7000 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem b124 : Good 799988 806988 :=
  block 799988 7000 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem b125 : Good 806988 813988 :=
  block 806988 7000 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem b126 : Good 813988 820988 :=
  block 813988 7000 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem b127 : Good 820988 827988 :=
  block 820988 7000 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem b128 : Good 827988 834988 :=
  block 827988 7000 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem b129 : Good 834988 841988 :=
  block 834988 7000 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem b130 : Good 841988 848988 :=
  block 841988 7000 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem b131 : Good 848988 855988 :=
  block 848988 7000 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem b132 : Good 855988 862988 :=
  block 855988 7000 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem b133 : Good 862988 869988 :=
  block 862988 7000 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem b134 : Good 869988 876988 :=
  block 869988 7000 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem b135 : Good 876988 883988 :=
  block 876988 7000 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem b136 : Good 883988 890988 :=
  block 883988 7000 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem b137 : Good 890988 897988 :=
  block 890988 7000 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem b138 : Good 897988 904988 :=
  block 897988 7000 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem b139 : Good 904988 911988 :=
  block 904988 7000 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem b140 : Good 911988 918988 :=
  block 911988 7000 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem b141 : Good 918988 925988 :=
  block 918988 7000 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem b142 : Good 925988 932988 :=
  block 925988 7000 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem b143 : Good 932988 939988 :=
  block 932988 7000 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem b144 : Good 939988 946988 :=
  block 939988 7000 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem b145 : Good 946988 953988 :=
  block 946988 7000 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem b146 : Good 953988 960988 :=
  block 953988 7000 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem b147 : Good 960988 967988 :=
  block 960988 7000 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem b148 : Good 967988 974988 :=
  block 967988 7000 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem b149 : Good 974988 981988 :=
  block 974988 7000 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem b150 : Good 981988 988988 :=
  block 981988 7000 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem b151 : Good 988988 995988 :=
  block 988988 7000 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem b152 : Good 995988 1000000 :=
  block 995988 4012 (by decide) (by decide) (by decide +kernel)

theorem interval : Good 799 1000000 :=
  (cat (cat (cat (cat (cat (cat (cat b0 b1) (cat b2 b3)) (cat (cat b4 b5) (cat b6 (cat b7 b8)))) (cat (cat (cat b9 b10) (cat b11 (cat b12 b13))) (cat (cat b14 b15) (cat b16 (cat b17 b18))))) (cat (cat (cat (cat b19 b20) (cat b21 b22)) (cat (cat b23 b24) (cat b25 (cat b26 b27)))) (cat (cat (cat b28 b29) (cat b30 (cat b31 b32))) (cat (cat b33 b34) (cat b35 (cat b36 b37))))))
    (cat (cat (cat (cat (cat b38 b39) (cat b40 b41)) (cat (cat b42 b43) (cat b44 (cat b45 b46)))) (cat (cat (cat b47 b48) (cat b49 (cat b50 b51))) (cat (cat b52 b53) (cat b54 (cat b55 b56))))) (cat (cat (cat (cat b57 b58) (cat b59 b60)) (cat (cat b61 b62) (cat b63 (cat b64 b65)))) (cat (cat (cat b66 b67) (cat b68 (cat b69 b70))) (cat (cat b71 b72) (cat b73 (cat b74 b75)))))))
    (cat (cat (cat (cat (cat (cat b76 b77) (cat b78 b79)) (cat (cat b80 b81) (cat b82 (cat b83 b84)))) (cat (cat (cat b85 b86) (cat b87 (cat b88 b89))) (cat (cat b90 b91) (cat b92 (cat b93 b94))))) (cat (cat (cat (cat b95 b96) (cat b97 b98)) (cat (cat b99 b100) (cat b101 (cat b102 b103)))) (cat (cat (cat b104 b105) (cat b106 (cat b107 b108))) (cat (cat b109 b110) (cat b111 (cat b112 b113))))))
    (cat (cat (cat (cat (cat b114 b115) (cat b116 b117)) (cat (cat b118 b119) (cat b120 (cat b121 b122)))) (cat (cat (cat b123 b124) (cat b125 (cat b126 b127))) (cat (cat b128 b129) (cat b130 (cat b131 b132))))) (cat (cat (cat (cat b133 b134) (cat b135 (cat b136 b137))) (cat (cat b138 b139) (cat b140 (cat b141 b142)))) (cat (cat (cat b143 b144) (cat b145 (cat b146 b147))) (cat (cat b148 b149) (cat b150 (cat b151 b152))))))))

/- The best uniform additive margin in this interval is 23. -/
set_option maxHeartbeats 0 in
theorem sharp : IsLeast {g : ℕ | ∃ n, 799 ≤ n ∧ n < 1000000 ∧
    g = n - digitProductSum n} 23 := by
  constructor
  · refine ⟨998, by decide, by decide, ?_⟩
    decide +kernel
  · rintro _ ⟨n, hn, hu, rfl⟩
    have h := interval n hn hu
    omega

end DivisorSieve093811

theorem OMA.solution : OMA.R_oeis_a093811_R2_H1_R1.H1 := by
  intro n hn hu
  have h := DivisorSieve093811.interval n hn hu
  omega
