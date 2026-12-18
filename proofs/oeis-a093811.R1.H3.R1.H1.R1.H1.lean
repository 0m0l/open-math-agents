import OMAReductions.R_oeis_a093811_R1_H3_R1_H1_R1
import Mathlib

namespace A93811Blocks
def mx (a b : Nat) : Nat := Nat.add a (Nat.sub b a)
def ind (z : Nat) : Nat := Nat.sub 1 (Nat.sub 1 z)
def bsel (b : Bool) (t e : Nat) : Nat := Bool.rec (motive := fun _ => Nat) e t b
def band (a b : Bool) : Bool := Bool.rec (motive := fun _ => Bool) false b a
def bor (a b : Bool) : Bool := Bool.rec (motive := fun _ => Bool) b true a
def bnot (a : Bool) : Bool := Bool.rec (motive := fun _ => Bool) true false a
def pz (y : Nat) : Nat := (Nat.mul (Nat.add (Nat.mod (Nat.div y 1) 10) (Nat.sub 1 (Nat.div y 1))) (Nat.mul (Nat.add (Nat.mod (Nat.div y 10) 10) (Nat.sub 1 (Nat.div y 10))) (Nat.mul (Nat.add (Nat.mod (Nat.div y 100) 10) (Nat.sub 1 (Nat.div y 100))) (Nat.mul (Nat.add (Nat.mod (Nat.div y 1000) 10) (Nat.sub 1 (Nat.div y 1000))) (Nat.mul (Nat.add (Nat.mod (Nat.div y 10000) 10) (Nat.sub 1 (Nat.div y 10000))) (Nat.mul (Nat.add (Nat.mod (Nat.div y 100000) 10) (Nat.sub 1 (Nat.div y 100000))) (Nat.add (Nat.mod (Nat.div y 1000000) 10) (Nat.sub 1 (Nat.div y 1000000)))))))))
def ub (X Y : Nat) : Nat := (mx (Nat.mul (Nat.add (Nat.mod (Nat.div Y 1000000) 10) (Nat.sub 1 (Nat.div Y 1000000))) (mx (Nat.mul (Nat.add (Nat.mod (Nat.div Y 100000) 10) (Nat.sub 1 (Nat.div Y 100000))) (mx (Nat.mul (Nat.add (Nat.mod (Nat.div Y 10000) 10) (Nat.sub 1 (Nat.div Y 10000))) (mx (Nat.mul (Nat.add (Nat.mod (Nat.div Y 1000) 10) (Nat.sub 1 (Nat.div Y 1000))) (mx (Nat.mul (Nat.add (Nat.mod (Nat.div Y 100) 10) (Nat.sub 1 (Nat.div Y 100))) (mx (Nat.mul (Nat.add (Nat.mod (Nat.div Y 10) 10) (Nat.sub 1 (Nat.div Y 10))) (mx (Nat.mul (Nat.add (Nat.mod (Nat.div Y 1) 10) (Nat.sub 1 (Nat.div Y 1))) 1) (Nat.mul (Nat.mul (ind (Nat.sub (Nat.div Y 1) (Nat.div X 1))) (mx (Nat.sub (Nat.mod (Nat.div Y 1) 10) 1) (Nat.sub 1 (Nat.div Y 10)))) 1))) (Nat.mul (Nat.mul (ind (Nat.sub (Nat.div Y 10) (Nat.div X 10))) (mx (Nat.sub (Nat.mod (Nat.div Y 10) 10) 1) (Nat.sub 1 (Nat.div Y 100)))) 9))) (Nat.mul (Nat.mul (ind (Nat.sub (Nat.div Y 100) (Nat.div X 100))) (mx (Nat.sub (Nat.mod (Nat.div Y 100) 10) 1) (Nat.sub 1 (Nat.div Y 1000)))) 81))) (Nat.mul (Nat.mul (ind (Nat.sub (Nat.div Y 1000) (Nat.div X 1000))) (mx (Nat.sub (Nat.mod (Nat.div Y 1000) 10) 1) (Nat.sub 1 (Nat.div Y 10000)))) 729))) (Nat.mul (Nat.mul (ind (Nat.sub (Nat.div Y 10000) (Nat.div X 10000))) (mx (Nat.sub (Nat.mod (Nat.div Y 10000) 10) 1) (Nat.sub 1 (Nat.div Y 100000)))) 6561))) (Nat.mul (Nat.mul (ind (Nat.sub (Nat.div Y 100000) (Nat.div X 100000))) (mx (Nat.sub (Nat.mod (Nat.div Y 100000) 10) 1) (Nat.sub 1 (Nat.div Y 1000000)))) 59049))) (Nat.mul (Nat.mul (ind (Nat.sub (Nat.div Y 1000000) (Nat.div X 1000000))) (mx (Nat.sub (Nat.mod (Nat.div Y 1000000) 10) 1) (Nat.sub 1 (Nat.div Y 10000000)))) 531441))

def lsum (f : Nat → Nat) (l : List Nat) : Nat := List.rec (motive := fun _ => Nat) 0 (fun a _ ih => Nat.add (f a) ih) l
def lchk (f : Nat → Nat) (B : Nat) (l : List Nat) : Nat → Bool :=
  List.rec (motive := fun _ => Nat → Bool) (fun acc => Nat.blt acc B)
    (fun a _ ih acc => (fun acc' => band (Nat.blt acc' B) (ih acc')) (Nat.add acc (f a))) l
def tailSum (s lo U : Nat) (D : List Nat) : Nat :=
  List.rec (motive := fun _ => Nat) 0 (fun a _ ih => Nat.add (bsel (Nat.blt (Nat.mul a 16) s) (ub (Nat.mul a lo) (Nat.mul a U)) 0) ih) D
def headL (s : Nat) (D : List Nat) : List Nat :=
  List.rec (motive := fun _ => List Nat) [] (fun a _ ih => Bool.rec (motive := fun _ => List Nat) ih (a :: ih) (Nat.ble s (Nat.mul a 16))) D
def single (H : List Nat) (B u : Nat) : Bool := Nat.blt (lsum (fun a => pz (Nat.mul a u)) H) B
def wheel (u : Nat) : Bool := band (Nat.blt 7 u) (bor (Nat.beq (Nat.mod u 2) 0) (bor (Nat.beq (Nat.mod u 3) 0) (bor (Nat.beq (Nat.mod u 5) 0) (Nat.beq (Nat.mod u 7) 0))))
def singleW (H : List Nat) (B u : Nat) : Bool := bor (wheel u) (single H B u)
def boxB (H : List Nat) (B x y r : Nat) : Bool :=
  lchk (fun a => Nat.mul (ub (Nat.div (Nat.mul a x) 10) (Nat.div (Nat.mul a y) 10)) (Nat.mod (Nat.mul a r) 10)) B H 0
def all10 (F : Nat → Bool) (q : Nat) : Bool :=
  band (F (Nat.mul 10 q)) (band (F (Nat.add (Nat.mul 10 q) 1)) (band (F (Nat.add (Nat.mul 10 q) 2)) (band (F (Nat.add (Nat.mul 10 q) 3)) (band (F (Nat.add (Nat.mul 10 q) 4)) (band (F (Nat.add (Nat.mul 10 q) 5)) (band (F (Nat.add (Nat.mul 10 q) 6)) (band (F (Nat.add (Nat.mul 10 q) 7)) (band (F (Nat.add (Nat.mul 10 q) 8)) (F (Nat.add (Nat.mul 10 q) 9))))))))))
def boxN (H : List Nat) (B r : Nat) (kids : Bool) (lb hb : Nat) (pw : Nat) : Bool :=
  (fun (x y : Nat) =>
    Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool)
        (Bool.rec (motive := fun _ => Bool) (bor (boxB H B x y r) kids) kids (Nat.beq (Nat.div x pw) (Nat.div y pw)))
        (singleW H B x) (Nat.beq x y))
      true (Nat.blt y x))
  (Nat.add lb (Nat.mod (Nat.sub (Nat.add r 10) (Nat.mod lb 10)) 10))
  (Nat.sub hb (Nat.mod (Nat.sub (Nat.add (Nat.mod hb 10) 10) r) 10))
def blk (H : List Nat) (B x0 U r : Nat) (t : Nat) : Nat → Bool :=
  Nat.rec (motive := fun _ => Nat → Bool)
    (fun q => bor (bor (Nat.blt q x0) (Nat.blt U q)) (bor (bnot (Nat.beq (Nat.mod q 10) r)) (singleW H B q)))
    (fun t ih q => Bool.rec (motive := fun _ => Bool)
       (boxN H B r (all10 ih q) (mx (Nat.mul q (Nat.pow 10 (Nat.succ t))) x0) (Nat.sub (Nat.add (Nat.mul q (Nat.pow 10 (Nat.succ t))) (Nat.sub (Nat.pow 10 (Nat.succ t)) 1)) (Nat.sub (Nat.add (Nat.mul q (Nat.pow 10 (Nat.succ t))) (Nat.sub (Nat.pow 10 (Nat.succ t)) 1)) U)) (Nat.pow 10 t))
       true
       (bor (Nat.blt U (Nat.mul q (Nat.pow 10 (Nat.succ t)))) (Nat.blt (Nat.add (Nat.mul q (Nat.pow 10 (Nat.succ t))) (Nat.sub (Nat.pow 10 (Nat.succ t)) 1)) x0)))
    t
def leafB (H : List Nat) (B lo U : Nat) : Bool :=
  band (bor (bor (Nat.blt 2 lo) (Nat.blt U 2)) (single H B 2))
  (band (bor (bor (Nat.blt 3 lo) (Nat.blt U 3)) (single H B 3))
  (band (bor (bor (Nat.blt 5 lo) (Nat.blt U 5)) (single H B 5))
  ((fun (x0 : Nat) => bor (Nat.blt U x0)
      (bor (lchk (fun a => ub (Nat.mul a x0) (Nat.mul a U)) B H 0)
        (band (blk H B x0 U 1 7 0) (band (blk H B x0 U 3 7 0) (band (blk H B x0 U 7 7 0) (blk H B x0 U 9 7 0))))))
    (mx lo 6))))
def leaf (N T s lo dsum : Nat) (D : List Nat) : Bool :=
  (fun (U : Nat) => bor (Nat.blt U lo)
    ((fun (tl : Nat) => band (Nat.blt (Nat.add dsum tl) T) (leafB (headL s D) (Nat.sub T (Nat.add dsum tl)) lo U))
      (tailSum s lo U D)))
  (Nat.div N s)
def hasDiv (p : Nat) : Bool := (bor (band (Nat.ble 4 p) (Nat.beq (Nat.mod p 2) 0)) (bor (band (Nat.ble 9 p) (Nat.beq (Nat.mod p 3) 0)) (bor (band (Nat.ble 25 p) (Nat.beq (Nat.mod p 5) 0)) (bor (band (Nat.ble 49 p) (Nat.beq (Nat.mod p 7) 0)) (bor (band (Nat.ble 121 p) (Nat.beq (Nat.mod p 11) 0)) (bor (band (Nat.ble 169 p) (Nat.beq (Nat.mod p 13) 0)) (bor (band (Nat.ble 289 p) (Nat.beq (Nat.mod p 17) 0)) (bor (band (Nat.ble 361 p) (Nat.beq (Nat.mod p 19) 0)) (bor (band (Nat.ble 529 p) (Nat.beq (Nat.mod p 23) 0)) (bor (band (Nat.ble 841 p) (Nat.beq (Nat.mod p 29) 0)) (bor (band (Nat.ble 961 p) (Nat.beq (Nat.mod p 31) 0)) (bor (band (Nat.ble 1369 p) (Nat.beq (Nat.mod p 37) 0)) (bor (band (Nat.ble 1681 p) (Nat.beq (Nat.mod p 41) 0)) (bor (band (Nat.ble 1849 p) (Nat.beq (Nat.mod p 43) 0)) (bor (band (Nat.ble 2209 p) (Nat.beq (Nat.mod p 47) 0)) (band (Nat.ble 2809 p) (Nat.beq (Nat.mod p 53) 0)))))))))))))))))
def dsel (N s lo : Nat) : Nat := (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.sub 1 (Nat.sub (Nat.mul s (Nat.mul (Nat.add lo 1) (Nat.add lo 1))) N)) (Nat.sub 1 (Nat.sub (Nat.mul s (Nat.mul (Nat.add lo 2) (Nat.add lo 2))) N))) (Nat.sub 1 (Nat.sub (Nat.mul s (Nat.mul (Nat.add lo 4) (Nat.add lo 4))) N))) (Nat.sub 1 (Nat.sub (Nat.mul s (Nat.mul (Nat.add lo 8) (Nat.add lo 8))) N))) (Nat.sub 1 (Nat.sub (Nat.mul s (Nat.mul (Nat.add lo 16) (Nat.add lo 16))) N))) (Nat.sub 1 (Nat.sub (Nat.mul s (Nat.mul (Nat.add lo 32) (Nat.add lo 32))) N))) (Nat.sub 1 (Nat.sub (Nat.mul s (Nat.mul (Nat.add lo 64) (Nat.add lo 64))) N))) (Nat.sub 1 (Nat.sub (Nat.mul s (Nat.mul (Nat.add lo 128) (Nat.add lo 128))) N))) (Nat.sub 1 (Nat.sub (Nat.mul s (Nat.mul (Nat.add lo 256) (Nat.add lo 256))) N))) (Nat.sub 1 (Nat.sub (Nat.mul s (Nat.mul (Nat.add lo 512) (Nat.add lo 512))) N))) (Nat.sub 1 (Nat.sub (Nat.mul s (Nat.mul (Nat.add lo 1024) (Nat.add lo 1024))) N))) (Nat.sub 1 (Nat.sub (Nat.mul s (Nat.mul (Nat.add lo 2048) (Nat.add lo 2048))) N))) (Nat.sub 1 (Nat.sub (Nat.mul s (Nat.mul (Nat.add lo 4096) (Nat.add lo 4096))) N)))
def rangeAll (F : Nat → Bool) (d lo : Nat) : Bool :=
  Nat.rec (motive := fun _ => Nat → Bool) (fun x => F x) (fun k ih x => band (ih x) (ih (Nat.add x (Nat.pow 2 k)))) d lo
def rangeL (F : Nat → Bool) (n x : Nat) : Bool :=
  Nat.rec (motive := fun _ => Nat → Bool) (fun _ => true) (fun _ ih x => band (F x) (ih (Nat.succ x))) n x
def newDs (s p : Nat) (D : List Nat) : List Nat :=
  List.rec (motive := fun _ => List Nat) D (fun a _ ih => Bool.rec (motive := fun _ => List Nat) (Nat.mul p a :: ih) ih (Nat.beq (Nat.mod s (Nat.mul p a)) 0)) D
def newSum (s p : Nat) (D : List Nat) : Nat :=
  List.rec (motive := fun _ => Nat) 0 (fun a _ ih => Nat.add (bsel (Nat.beq (Nat.mod s (Nat.mul p a)) 0) 0 (pz (Nat.mul p a))) ih) D
def kidG (g : Nat → List Nat → Nat → Nat → Bool) (N s : Nat) (D : List Nat) (dsum p : Nat) : Bool :=
  bor (Nat.blt N (Nat.mul s (Nat.mul p p))) (bor (hasDiv p) (g (Nat.mul s p) (newDs s p D) (Nat.add dsum (newSum s p D)) p))
def node (N T : Nat) (f : Nat) : Nat → List Nat → Nat → Nat → Bool :=
  Nat.rec (motive := fun _ => Nat → List Nat → Nat → Nat → Bool) (fun _ _ _ _ => false)
    (fun _ ih s D dsum lo => band (leaf N T s lo dsum D)
      ((fun (d : Nat) => band (Nat.blt N (Nat.mul s (Nat.mul (Nat.add lo (Nat.pow 2 d)) (Nat.add lo (Nat.pow 2 d)))))
        (rangeAll (kidG ih N s D dsum) d lo))
       (dsel N s lo)))
    f
def stepSt (st : Nat × List Nat × Nat) (p : Nat) : Nat × List Nat × Nat :=
  (Nat.mul st.1 p, newDs st.1 p st.2.1, Nat.add st.2.2 (newSum st.1 p st.2.1))
def stOf (fs : List Nat) : Nat × List Nat × Nat := List.foldl stepSt (1, [1], 1) fs

open OMA.S_oeis_a093811

def Pz (n : Nat) : Nat := (Nat.digits 10 n).prod

theorem Pz_zero : Pz 0 = 1 := by simp [Pz]

theorem Pz_step (y : Nat) : Pz y = (y % 10 + (1 - y)) * Pz (y / 10) := by
  rcases Nat.eq_zero_or_pos y with rfl | hy
  · simp [Pz]
  · have h1 : 1 - y = 0 := by omega
    rw [Pz, Nat.digits_def' (by norm_num) hy, List.prod_cons, h1, Nat.add_zero]
    rfl

theorem Pz_le9 (y : Nat) : Pz y ≤ 9 * Pz (y / 10) := by
  rw [Pz_step y]
  apply Nat.mul_le_mul_right
  omega

theorem Pz_le_pow (i : Nat) : ∀ y, Pz y ≤ 9 ^ i * Pz (y / 10 ^ i) := by
  induction i with
  | zero => intro y; simp
  | succ i ih =>
    intro y
    calc Pz y ≤ 9 ^ i * Pz (y / 10 ^ i) := ih y
      _ ≤ 9 ^ i * (9 * Pz (y / 10 ^ i / 10)) := Nat.mul_le_mul_left _ (Pz_le9 _)
      _ = 9 ^ (i + 1) * Pz (y / 10 ^ (i + 1)) := by
        rw [Nat.div_div_eq_div_mul, ← pow_succ]; ring

theorem Pz_stepi (y i : Nat) : Pz (y / 10 ^ i) = (y / 10 ^ i % 10 + (1 - y / 10 ^ i)) * Pz (y / 10 ^ (i + 1)) := by
  rw [Pz_step (y / 10 ^ i), Nat.div_div_eq_div_mul, ← pow_succ]

theorem pz_eq (y : Nat) (hy : y < 10 ^ 7) : pz y = Pz y := by
  have e : pz y = (y / 10 ^ 0 % 10 + (1 - y / 10 ^ 0)) * ((y / 10 ^ 1 % 10 + (1 - y / 10 ^ 1)) *
      ((y / 10 ^ 2 % 10 + (1 - y / 10 ^ 2)) * ((y / 10 ^ 3 % 10 + (1 - y / 10 ^ 3)) *
      ((y / 10 ^ 4 % 10 + (1 - y / 10 ^ 4)) * ((y / 10 ^ 5 % 10 + (1 - y / 10 ^ 5)) *
      (y / 10 ^ 6 % 10 + (1 - y / 10 ^ 6))))))) := rfl
  have h7 : y / 10 ^ 7 = 0 := Nat.div_eq_of_lt hy
  have e2 : Pz y = Pz (y / 10 ^ 0) := by simp
  rw [e, e2, Pz_stepi y 0, Pz_stepi y 1, Pz_stepi y 2, Pz_stepi y 3, Pz_stepi y 4, Pz_stepi y 5,
    Pz_stepi y 6, h7, Pz_zero, Nat.mul_one]

theorem mx_eq (a b : Nat) : mx a b = max a b := by
  show a + (b - a) = max a b
  omega


theorem ub_step (X Y P P' G R : Nat) (hP : P' = P * 10) (hG : ∀ y, Pz y ≤ G * Pz (y / P))
    (hc : ∀ u, X ≤ u → u ≤ Y → u / P = Y / P → Pz u ≤ Pz (Y / P) * R) :
    ∀ u, X ≤ u → u ≤ Y → u / P' = Y / P' →
      Pz u ≤ Pz (Y / P') * mx ((Y / P % 10 + (1 - Y / P)) * R)
        (ind (Y / P - X / P) * mx (Y / P % 10 - 1) (1 - Y / P') * G) := by
  intro u hXu huY hq
  have hd : ∀ z, z / P' = z / P / 10 := fun z => by
    rw [Nat.div_div_eq_div_mul, hP]
  rw [hd, hd] at hq
  rw [hd Y]
  have hui : u / P ≤ Y / P := Nat.div_le_div_right huY
  have hxi : X / P ≤ u / P := Nat.div_le_div_right hXu
  have h2 : Pz u ≤ G * Pz (u / P) := hG u
  have h1 := hc u hXu huY
  generalize u / P = ui at hui hxi hq h2 h1
  generalize Y / P = Yi at hui hq h1 ⊢
  generalize X / P = Xi at hxi ⊢
  rw [mx_eq, mx_eq]
  by_cases he : ui = Yi
  · have h1 := h1 he
    rw [Pz_step Yi] at h1
    calc Pz u ≤ (Yi % 10 + (1 - Yi)) * Pz (Yi / 10) * R := h1
      _ = Pz (Yi / 10) * ((Yi % 10 + (1 - Yi)) * R) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (le_max_left _ _)
  · have hlt : ui < Yi := lt_of_le_of_ne hui he
    have hind : ind (Yi - Xi) = 1 := by
      show 1 - (1 - (Yi - Xi)) = 1
      omega
    have hF : ui % 10 + (1 - ui) ≤ max (Yi % 10 - 1) (1 - Yi / 10) := by
      rcases Nat.eq_zero_or_pos (Yi / 10) with h0 | h0
      · rw [h0]; omega
      · omega
    rw [Pz_step ui, hq] at h2
    rw [hind, Nat.one_mul]
    calc Pz u ≤ G * ((ui % 10 + (1 - ui)) * Pz (Yi / 10)) := h2
      _ ≤ G * (max (Yi % 10 - 1) (1 - Yi / 10) * Pz (Yi / 10)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hF)
      _ = Pz (Yi / 10) * (max (Yi % 10 - 1) (1 - Yi / 10) * G) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (le_max_right _ _)

theorem pg (i : Nat) (P G : Nat) (hP : P = 10 ^ i) (hG : G = 9 ^ i) : ∀ y, Pz y ≤ G * Pz (y / P) := by
  subst hP hG; exact Pz_le_pow i

theorem ub_sound (X Y u : Nat) (hY : Y < 10000000) (hXu : X ≤ u) (huY : u ≤ Y) : Pz u ≤ ub X Y := by
  have c0 : ∀ u, X ≤ u → u ≤ Y → u / 1 = Y / 1 → Pz u ≤ Pz (Y / 1) * 1 := by
    intro u _ _ h; simp at h; subst h; simp
  have c1 := ub_step X Y 1 10 1 _ (by norm_num) (pg 0 _ _ (by norm_num) (by norm_num)) c0
  have c2 := ub_step X Y 10 100 9 _ (by norm_num) (pg 1 _ _ (by norm_num) (by norm_num)) c1
  have c3 := ub_step X Y 100 1000 81 _ (by norm_num) (pg 2 _ _ (by norm_num) (by norm_num)) c2
  have c4 := ub_step X Y 1000 10000 729 _ (by norm_num) (pg 3 _ _ (by norm_num) (by norm_num)) c3
  have c5 := ub_step X Y 10000 100000 6561 _ (by norm_num) (pg 4 _ _ (by norm_num) (by norm_num)) c4
  have c6 := ub_step X Y 100000 1000000 59049 _ (by norm_num) (pg 5 _ _ (by norm_num) (by norm_num)) c5
  have c7 := ub_step X Y 1000000 10000000 531441 _ (by norm_num) (pg 6 _ _ (by norm_num) (by norm_num)) c6
  have h := c7 u hXu huY (by rw [Nat.div_eq_of_lt hY, Nat.div_eq_of_lt (lt_of_le_of_lt huY hY)])
  have h0 : Pz (Y / 10000000) = 1 := by rw [Nat.div_eq_of_lt hY, Pz_zero]
  rw [h0, Nat.one_mul] at h
  exact h

theorem band_t {a b : Bool} : band a b = true ↔ a = true ∧ b = true := by cases a <;> simp [band]
theorem bor_t {a b : Bool} : bor a b = true ↔ a = true ∨ b = true := by cases a <;> simp [bor]
theorem bnot_t {a : Bool} : bnot a = true ↔ a = false := by cases a <;> simp [bnot]
theorem blt_t {a b : Nat} : Nat.blt a b = true ↔ a < b := by simp [Nat.blt_eq]
theorem ble_t {a b : Nat} : Nat.ble a b = true ↔ a ≤ b := by simp [Nat.ble_eq]
theorem beq_t {a b : Nat} : Nat.beq a b = true ↔ a = b := by simp [Nat.beq_eq]
theorem bsel_eq (b : Bool) (t e : Nat) : bsel b t e = if b = true then t else e := by cases b <;> rfl

theorem lchk_sound (f : Nat → Nat) (B : Nat) : ∀ (l : List Nat) (acc : Nat), lchk f B l acc = true → acc + lsum f l < B
  | [], acc, h => by
    have h' : Nat.blt acc B = true := h
    rw [blt_t] at h'; simpa [lsum] using h'
  | a :: l, acc, h => by
    have h' : band (Nat.blt (acc + f a) B) (lchk f B l (acc + f a)) = true := h
    rw [band_t] at h'
    have := lchk_sound f B l _ h'.2
    show acc + (f a + lsum f l) < B
    omega

theorem lsum_cons (f : Nat → Nat) (a : Nat) (l : List Nat) : lsum f (a :: l) = f a + lsum f l := rfl
theorem lsum_nil (f : Nat → Nat) : lsum f [] = 0 := rfl

theorem lsum_le (f g : Nat → Nat) : ∀ (l : List Nat), (∀ a ∈ l, f a ≤ g a) → lsum f l ≤ lsum g l
  | [], _ => le_refl _
  | a :: l, h => by
    rw [lsum_cons, lsum_cons]
    exact Nat.add_le_add (h a (by simp)) (lsum_le f g l (fun b hb => h b (by simp [hb])))

theorem lsum_eq_map (f : Nat → Nat) : ∀ (l : List Nat), lsum f l = (l.map f).sum
  | [] => rfl
  | a :: l => by rw [lsum_cons, lsum_eq_map f l]; simp

theorem not_prime_of_div (p e : Nat) (h1 : e < p) (h2 : p % e = 0) (he : 2 ≤ e) : ¬ p.Prime := by
  intro hp
  have hd : e ∣ p := Nat.dvd_of_mod_eq_zero h2
  rcases hp.eq_one_or_self_of_dvd e hd with h | h <;> omega

theorem hasDiv_sound (p : Nat) (h : hasDiv p = true) : ¬ p.Prime := by
  simp only [hasDiv, bor_t, band_t, ble_t, beq_t] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
    exact not_prime_of_div p _ (by nlinarith [h.1]) h.2 (by norm_num)

theorem wheel_sound (u : Nat) (h : wheel u = true) : ¬ u.Prime := by
  simp only [wheel, bor_t, band_t, blt_t, beq_t] at h
  obtain ⟨h7, h⟩ := h
  rcases h with h | h | h | h
  · exact not_prime_of_div u 2 (by omega) h (by norm_num)
  · exact not_prime_of_div u 3 (by omega) h (by norm_num)
  · exact not_prime_of_div u 5 (by omega) h (by norm_num)
  · exact not_prime_of_div u 7 (by omega) h (by norm_num)

-- sums over H of the digit products of a*u
def HS (H : List Nat) (u : Nat) : Nat := lsum (fun a => Pz (a * u)) H

def HOK (H : List Nat) (U : Nat) : Prop := ∀ a ∈ H, 0 < a ∧ a * U < 10000000

theorem single_sound (H : List Nat) (B U u : Nat) (hH : HOK H U) (hu : u ≤ U) (h : single H B u = true) : HS H u < B := by
  have h' : Nat.blt (lsum (fun a => pz (Nat.mul a u)) H) B = true := h
  rw [blt_t] at h'
  have e : lsum (fun a => pz (Nat.mul a u)) H = HS H u := by
    unfold HS
    rw [lsum_eq_map, lsum_eq_map]
    congr 1
    apply List.map_congr_left
    intro a ha
    exact pz_eq _ (lt_of_le_of_lt (Nat.mul_le_mul_left a hu) (hH a ha).2)
  rw [← e]; exact h'

theorem singleW_sound (H : List Nat) (B U u : Nat) (hH : HOK H U) (hu : u ≤ U) (hp : u.Prime)
    (h : singleW H B u = true) : HS H u < B := by
  unfold singleW at h
  rw [bor_t] at h
  rcases h with h | h
  · exact absurd hp (wheel_sound u h)
  · exact single_sound H B U u hH hu h

theorem boxB_sound (H : List Nat) (B x y r U : Nat) (hH : HOK H U) (hyU : y ≤ U) (hr : r < 10)
    (h : boxB H B x y r = true) (u : Nat) (hxu : x ≤ u) (huy : u ≤ y) (hur : u % 10 = r) (hu1 : 1 ≤ u) :
    HS H u < B := by
  have h1 := lchk_sound _ B H 0 h
  rw [Nat.zero_add] at h1
  refine lt_of_le_of_lt ?_ h1
  unfold HS
  apply lsum_le
  intro a ha
  obtain ⟨ha0, haU⟩ := hH a ha
  show Pz (a * u) ≤ ub (a * x / 10) (a * y / 10) * (a * r % 10)
  have hau : 1 ≤ a * u := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  have hm : a * u % 10 = a * r % 10 := by
    have e1 := Nat.mul_mod a u 10
    have e2 := Nat.mul_mod a r 10
    rw [hur] at e1
    rw [Nat.mod_eq_of_lt hr] at e2
    rw [e1, e2]
  rw [Pz_step (a * u), hm, show 1 - a * u = 0 by omega, Nat.add_zero, Nat.mul_comm]
  apply Nat.mul_le_mul_right
  have hay : a * y < 10000000 := lt_of_le_of_lt (Nat.mul_le_mul_left a hyU) haU
  apply ub_sound
  · omega
  · exact Nat.div_le_div_right (Nat.mul_le_mul_left a hxu)
  · exact Nat.div_le_div_right (Nat.mul_le_mul_left a huy)

theorem all10_sound (F : Nat → Bool) (q : Nat) (h : all10 F q = true) : ∀ j, j < 10 → F (10 * q + j) = true := by
  simp only [all10, band_t] at h
  intro j hj
  interval_cases j
  · simpa using h.1
  all_goals first
    | exact h.2.1 | exact h.2.2.1 | exact h.2.2.2.1 | exact h.2.2.2.2.1 | exact h.2.2.2.2.2.1
    | exact h.2.2.2.2.2.2.1 | exact h.2.2.2.2.2.2.2.1 | exact h.2.2.2.2.2.2.2.2.1 | exact h.2.2.2.2.2.2.2.2.2


theorem boolrec_t (f t c : Bool) :
    (Bool.rec (motive := fun _ => Bool) f t c = true) ↔ ((c = false ∧ f = true) ∨ (c = true ∧ t = true)) := by
  cases c <;> simp

theorem blt_f {a b : Nat} : Nat.blt a b = false ↔ ¬ a < b := by
  rw [← blt_t]; cases Nat.blt a b <;> simp

theorem beq_f {a b : Nat} : Nat.beq a b = false ↔ a ≠ b := by
  constructor
  · intro h e
    rw [← beq_t] at e
    rw [e] at h
    exact Bool.noConfusion h
  · intro h
    cases e : Nat.beq a b
    · rfl
    · exact absurd (beq_t.mp e) h

theorem bor_f {a b : Bool} : bor a b = false ↔ a = false ∧ b = false := by cases a <;> simp [bor]

theorem boxN_sound (H : List Nat) (B r U : Nat) (kids : Bool) (lb hb pw : Nat) (hH : HOK H U) (hbU : hb ≤ U)
    (h : boxN H B r kids lb hb pw = true)
    (hk : kids = true → ∀ u, lb ≤ u → u ≤ hb → u % 10 = r → u.Prime → HS H u < B)
    (u : Nat) (hlu : lb ≤ u) (huh : u ≤ hb) (hur : u % 10 = r) (hp : u.Prime) : HS H u < B := by
  have hr : r < 10 := hur ▸ Nat.mod_lt _ (by norm_num)
  have hx : Nat.add lb (Nat.mod (Nat.sub (Nat.add r 10) (Nat.mod lb 10)) 10) ≤ u := by
    show lb + (r + 10 - lb % 10) % 10 ≤ u
    omega
  have hy : u ≤ Nat.sub hb (Nat.mod (Nat.sub (Nat.add (Nat.mod hb 10) 10) r) 10) := by
    show u ≤ hb - (hb % 10 + 10 - r) % 10
    omega
  have hyh : Nat.sub hb (Nat.mod (Nat.sub (Nat.add (Nat.mod hb 10) 10) r) 10) ≤ hb := Nat.sub_le _ _
  unfold boxN at h
  generalize Nat.add lb (Nat.mod (Nat.sub (Nat.add r 10) (Nat.mod lb 10)) 10) = x at h hx
  generalize Nat.sub hb (Nat.mod (Nat.sub (Nat.add (Nat.mod hb 10) 10) r) 10) = y at h hy hyh
  simp only [boolrec_t, bor_t, blt_t, blt_f, beq_t, beq_f, and_true] at h
  rcases h with ⟨_, h⟩ | hlt
  · rcases h with ⟨_, h⟩ | ⟨hxy, hs⟩
    · rcases h with ⟨_, hb' | hk'⟩ | ⟨_, hk'⟩
      · exact boxB_sound H B x y r U hH (by omega) hr hb' u hx hy hur hp.one_lt.le
      · exact hk hk' u hlu huh hur hp
      · exact hk hk' u hlu huh hur hp
    · have hux : u = x := by omega
      subst hux
      exact singleW_sound H B U u hH (by omega) hp hs
  · omega

theorem blk_succ (H : List Nat) (B x0 U r t q : Nat) : blk H B x0 U r (t+1) q =
    Bool.rec (motive := fun _ => Bool)
      (boxN H B r (all10 (blk H B x0 U r t) q) (mx (q * 10 ^ (t+1)) x0)
        (q * 10 ^ (t+1) + (10 ^ (t+1) - 1) - (q * 10 ^ (t+1) + (10 ^ (t+1) - 1) - U)) (10 ^ t))
      true
      (bor (Nat.blt U (q * 10 ^ (t+1))) (Nat.blt (q * 10 ^ (t+1) + (10 ^ (t+1) - 1)) x0)) := rfl

theorem blk_sound (H : List Nat) (B x0 U r : Nat) (hH : HOK H U) :
    ∀ t q, blk H B x0 U r t q = true → ∀ u, x0 ≤ u → u ≤ U → u % 10 = r → u.Prime → u / 10 ^ t = q →
      HS H u < B := by
  intro t
  induction t with
  | zero =>
    intro q h u h1 h2 h3 hp h4
    rw [pow_zero, Nat.div_one] at h4
    subst h4
    have h' : bor (bor (Nat.blt u x0) (Nat.blt U u)) (bor (bnot (Nat.beq (u % 10) r)) (singleW H B u)) = true := h
    simp only [bor_t, blt_t, bnot_t, beq_f] at h'
    rcases h' with (c | c) | c | c
    · omega
    · omega
    · exact absurd h3 c
    · exact singleW_sound H B U u hH h2 hp c
  | succ t ih =>
    intro q h u h1 h2 h3 hp h4
    rw [blk_succ] at h
    have hP : 0 < 10 ^ (t+1) := by positivity
    have e1 : q * 10 ^ (t+1) ≤ u := h4 ▸ Nat.div_mul_le_self u _
    have e2 : u < q * 10 ^ (t+1) + 10 ^ (t+1) := h4 ▸ Nat.lt_div_mul_add hP
    simp only [boolrec_t, bor_f, blt_f, bor_t, blt_t, and_true] at h
    rcases h with ⟨⟨c1, c2⟩, h⟩ | c
    · refine boxN_sound H B r U _ _ _ _ hH (by omega) h ?_ u (by rw [mx_eq]; omega) (by omega) h3 hp
      intro hk v hv1 hv2 hv3 hvp
      rw [mx_eq] at hv1
      have hvq : v / 10 ^ (t+1) = q := by
        apply Nat.div_eq_of_lt_le
        · omega
        · rw [Nat.succ_mul]; omega
      have hd : v / 10 ^ t = 10 * q + v / 10 ^ t % 10 := by
        have e3 : v / 10 ^ t / 10 = q := by
          rw [Nat.div_div_eq_div_mul, ← pow_succ]; exact hvq
        have e4 := Nat.div_add_mod (v / 10 ^ t) 10
        rw [e3] at e4
        omega
      have hj := all10_sound _ q hk (v / 10 ^ t % 10) (Nat.mod_lt _ (by norm_num))
      exact ih _ hj v (by omega) (by omega) hv3 hvp hd
    · omega

theorem leafB_sound (H : List Nat) (B lo U : Nat) (hH : HOK H U) (hU : U < 10000000)
    (h : leafB H B lo U = true) (u : Nat) (hp : u.Prime) (h1 : lo ≤ u) (h2 : u ≤ U) : HS H u < B := by
  unfold leafB at h
  simp only [band_t, bor_t, blt_t] at h
  obtain ⟨c2, c3, c5, c7⟩ := h
  have hu2 := hp.two_le
  by_cases e2 : u = 2
  · subst e2
    rcases c2 with (c | c) | c
    · omega
    · omega
    · exact single_sound H B U 2 hH h2 c
  by_cases e3 : u = 3
  · subst e3
    rcases c3 with (c | c) | c
    · omega
    · omega
    · exact single_sound H B U 3 hH h2 c
  by_cases e5 : u = 5
  · subst e5
    rcases c5 with (c | c) | c
    · omega
    · omega
    · exact single_sound H B U 5 hH h2 c
  have hodd : u % 2 = 1 := by
    rcases Nat.mod_two_eq_zero_or_one u with h0 | h0
    · have := hp.eq_one_or_self_of_dvd 2 (Nat.dvd_of_mod_eq_zero h0)
      omega
    · exact h0
  have h5 : u % 5 ≠ 0 := fun h0 => by
    have := hp.eq_one_or_self_of_dvd 5 (Nat.dvd_of_mod_eq_zero h0)
    omega
  have hx0 : mx lo 6 ≤ u := by rw [mx_eq]; omega
  rcases c7 with c | c | c
  · omega
  · have hc := lchk_sound _ B H 0 c
    rw [Nat.zero_add] at hc
    refine lt_of_le_of_lt ?_ hc
    unfold HS
    apply lsum_le
    intro a ha
    obtain ⟨_, haU⟩ := hH a ha
    show Pz (a * u) ≤ ub (a * mx lo 6) (a * U)
    exact ub_sound _ _ _ haU (Nat.mul_le_mul_left a hx0) (Nat.mul_le_mul_left a h2)
  · obtain ⟨b1, b3, b7, b9⟩ := c
    have hq : u / 10 ^ 7 = 0 := Nat.div_eq_of_lt (by norm_num; omega)
    have hr : u % 10 = 1 ∨ u % 10 = 3 ∨ u % 10 = 7 ∨ u % 10 = 9 := by omega
    rcases hr with hr | hr | hr | hr
    · exact blk_sound H B _ U 1 hH 7 0 b1 u hx0 h2 hr hp hq
    · exact blk_sound H B _ U 3 hH 7 0 b3 u hx0 h2 hr hp hq
    · exact blk_sound H B _ U 7 hH 7 0 b7 u hx0 h2 hr hp hq
    · exact blk_sound H B _ U 9 hH 7 0 b9 u hx0 h2 hr hp hq

def dps (n : Nat) : Nat := ∑ d ∈ n.divisors, Pz d

def Inv (s : Nat) (D : List Nat) (dsum : Nat) : Prop :=
  0 < s ∧ D.Nodup ∧ (∀ d, d ∈ D ↔ d ∣ s) ∧ dsum = lsum Pz D

theorem inv_toFinset {s : Nat} {D : List Nat} {dsum : Nat} (hI : Inv s D dsum) : D.toFinset = s.divisors := by
  ext d
  rw [List.mem_toFinset, Nat.mem_divisors, hI.2.2.1 d]
  exact ⟨fun h => ⟨h, hI.1.ne'⟩, fun h => h.1⟩

theorem sum_D (f : Nat → Nat) {s : Nat} {D : List Nat} {dsum : Nat} (hI : Inv s D dsum) :
    ∑ d ∈ s.divisors, f d = lsum f D := by
  rw [← inv_toFinset hI, List.sum_toFinset _ hI.2.1, lsum_eq_map]

theorem dps_inv {s : Nat} {D : List Nat} {dsum : Nat} (hI : Inv s D dsum) : dps s = dsum := by
  unfold dps
  rw [sum_D Pz hI, hI.2.2.2]

theorem dps_le (s u : Nat) {D : List Nat} {dsum : Nat} (hI : Inv s D dsum) (hp : u.Prime) :
    dps (s * u) ≤ dsum + lsum (fun a => Pz (a * u)) D := by
  have hs := hI.1
  have hsub : (s * u).divisors ⊆ s.divisors ∪ s.divisors.image (fun a => a * u) := by
    intro d hd
    rw [Nat.mem_divisors] at hd
    rw [Finset.mem_union, Finset.mem_image]
    by_cases hud : u ∣ d
    · obtain ⟨e, rfl⟩ := hud
      right
      refine ⟨e, ?_, by ring⟩
      rw [Nat.mem_divisors]
      refine ⟨?_, hs.ne'⟩
      have : u * e ∣ u * s := by rw [mul_comm u s]; exact hd.1
      exact Nat.dvd_of_mul_dvd_mul_left hp.pos this
    · left
      rw [Nat.mem_divisors]
      refine ⟨?_, hs.ne'⟩
      have hc : Nat.Coprime d u := ((Nat.Prime.coprime_iff_not_dvd hp).mpr hud).symm
      exact hc.dvd_of_dvd_mul_right hd.1
  unfold dps
  calc ∑ d ∈ (s * u).divisors, Pz d ≤ ∑ d ∈ s.divisors ∪ s.divisors.image (fun a => a * u), Pz d :=
        Finset.sum_le_sum_of_subset hsub
    _ ≤ ∑ d ∈ s.divisors, Pz d + ∑ d ∈ s.divisors.image (fun a => a * u), Pz d := by
        have := Finset.sum_union_inter (s₁ := s.divisors) (s₂ := s.divisors.image (fun a => a * u)) (f := Pz)
        omega
    _ = dsum + lsum (fun a => Pz (a * u)) D := by
        rw [Finset.sum_image (fun x _ y _ hxy => Nat.eq_of_mul_eq_mul_right hp.pos hxy)]
        rw [sum_D Pz hI, sum_D (fun a => Pz (a * u)) hI, hI.2.2.2]

theorem headL_cons (s a : Nat) (D : List Nat) : headL s (a :: D) =
    Bool.rec (motive := fun _ => List Nat) (headL s D) (a :: headL s D) (Nat.ble s (Nat.mul a 16)) := rfl

theorem tailSum_cons (s lo U a : Nat) (D : List Nat) : tailSum s lo U (a :: D) =
    bsel (Nat.blt (Nat.mul a 16) s) (ub (Nat.mul a lo) (Nat.mul a U)) 0 + tailSum s lo U D := rfl

theorem headL_sub (s : Nat) : ∀ (D : List Nat) (a : Nat), a ∈ headL s D → a ∈ D := by
  intro D
  induction D with
  | nil => intro a h; exact h
  | cons b D ih =>
    intro a h
    rw [headL_cons] at h
    cases e : Nat.ble s (Nat.mul b 16)
    · rw [e] at h
      exact List.mem_cons_of_mem b (ih a h)
    · rw [e] at h
      rcases List.mem_cons.mp h with h | h
      · rw [h]; exact List.mem_cons_self
      · exact List.mem_cons_of_mem b (ih a h)

theorem split_bound (s lo U u : Nat) (hlo : lo ≤ u) (huU : u ≤ U) :
    ∀ D : List Nat, (∀ a ∈ D, a * U < 10000000) →
    lsum (fun a => Pz (a * u)) D ≤ tailSum s lo U D + HS (headL s D) u := by
  intro D
  induction D with
  | nil => intro _; exact Nat.zero_le _
  | cons a D ih =>
    intro hD
    have ih' := ih (fun b hb => hD b (List.mem_cons_of_mem a hb))
    have haU := hD a List.mem_cons_self
    rw [lsum_cons, tailSum_cons, headL_cons]
    unfold HS at ih' ⊢
    by_cases hc : a * 16 < s
    · have e1 : Nat.blt (Nat.mul a 16) s = true := blt_t.mpr hc
      have e2 : Nat.ble s (Nat.mul a 16) = false := by
        cases h : Nat.ble s (Nat.mul a 16)
        · rfl
        · exact absurd (ble_t.mp h) (by show ¬ s ≤ a * 16; omega)
      rw [e1, e2, bsel_eq, if_pos rfl]
      have : Pz (a * u) ≤ ub (Nat.mul a lo) (Nat.mul a U) :=
        ub_sound _ _ _ haU (Nat.mul_le_mul_left a hlo) (Nat.mul_le_mul_left a huU)
      show Pz (a * u) + lsum (fun a => Pz (a * u)) D ≤
        ub (Nat.mul a lo) (Nat.mul a U) + tailSum s lo U D + lsum (fun a => Pz (a * u)) (headL s D)
      omega
    · have e1 : Nat.blt (Nat.mul a 16) s = false := by
        cases h : Nat.blt (Nat.mul a 16) s
        · rfl
        · exact absurd (blt_t.mp h) hc
      have e2 : Nat.ble s (Nat.mul a 16) = true := ble_t.mpr (by show s ≤ a * 16; omega)
      rw [e1, e2, bsel_eq, if_neg (by simp)]
      show Pz (a * u) + lsum (fun a => Pz (a * u)) D ≤
        0 + tailSum s lo U D + (Pz (a * u) + lsum (fun a => Pz (a * u)) (headL s D))
      omega

theorem leaf_sound (N T s lo dsum : Nat) (D : List Nat) (hN : N < 10000000) (hI : Inv s D dsum)
    (h : leaf N T s lo dsum D = true) (u : Nat) (hp : u.Prime) (hlo : lo ≤ u) (hsu : s * u ≤ N) :
    dps (s * u) < T := by
  have hs := hI.1
  have huU : u ≤ N / s := (Nat.le_div_iff_mul_le hs).mpr (by rw [mul_comm]; exact hsu)
  have hDU : ∀ a ∈ D, 0 < a ∧ a * (N / s) < 10000000 := by
    intro a ha
    have had : a ∣ s := (hI.2.2.1 a).mp ha
    have ha0 : 0 < a := Nat.pos_of_dvd_of_pos had hs
    refine ⟨ha0, lt_of_le_of_lt ?_ hN⟩
    calc a * (N / s) ≤ s * (N / s) := Nat.mul_le_mul_right _ (Nat.le_of_dvd hs had)
      _ ≤ N := Nat.mul_div_le N s
  unfold leaf at h
  simp only [bor_t, band_t, blt_t] at h
  rcases h with h | ⟨h1, h2⟩
  · have h' : N / s < lo := h
    omega
  · have hH : HOK (headL s D) (N / s) := fun a ha => hDU a (headL_sub s D a ha)
    have hb := leafB_sound _ _ lo (N / s) hH (lt_of_le_of_lt (Nat.div_le_self N s) hN) h2 u hp hlo huU
    have hb' : HS (headL s D) u < T - (dsum + tailSum s lo (N / s) D) := hb
    have h1' : dsum + tailSum s lo (N / s) D < T := h1
    have hsp := split_bound s lo (N / s) u hlo huU D (fun a ha => (hDU a ha).2)
    have hd := dps_le s u hI hp
    omega

def ndA (s p : Nat) (E L : List Nat) : List Nat :=
  List.rec (motive := fun _ => List Nat) E (fun a _ ih => Bool.rec (motive := fun _ => List Nat)
    (Nat.mul p a :: ih) ih (Nat.beq (Nat.mod s (Nat.mul p a)) 0)) L

theorem newDs_eq (s p : Nat) (D : List Nat) : newDs s p D = ndA s p D D := rfl

theorem beq_dvd_t {s m : Nat} (h : m ∣ s) : Nat.beq (Nat.mod s m) 0 = true :=
  beq_t.mpr (Nat.mod_eq_zero_of_dvd h)

theorem beq_dvd_f {s m : Nat} (h : ¬ m ∣ s) : Nat.beq (Nat.mod s m) 0 = false :=
  beq_f.mpr (fun h0 => h (Nat.dvd_of_mod_eq_zero h0))

theorem ndA_cons (s p : Nat) (E : List Nat) (a : Nat) (L : List Nat) :
    ndA s p E (a :: L) = if p * a ∣ s then ndA s p E L else p * a :: ndA s p E L := by
  have e : ndA s p E (a :: L) = Bool.rec (motive := fun _ => List Nat) (Nat.mul p a :: ndA s p E L)
      (ndA s p E L) (Nat.beq (Nat.mod s (Nat.mul p a)) 0) := rfl
  rw [e]
  by_cases h : p * a ∣ s
  · rw [beq_dvd_t (m := Nat.mul p a) h, if_pos h]
  · rw [beq_dvd_f (m := Nat.mul p a) h, if_neg h]
    rfl

theorem newSum_cons (s p a : Nat) (L : List Nat) (hpa : p * a < 10000000) :
    newSum s p (a :: L) = (if p * a ∣ s then 0 else Pz (p * a)) + newSum s p L := by
  have e : newSum s p (a :: L) = bsel (Nat.beq (Nat.mod s (Nat.mul p a)) 0) 0 (pz (Nat.mul p a)) + newSum s p L := rfl
  rw [e]
  by_cases h : p * a ∣ s
  · rw [beq_dvd_t (m := Nat.mul p a) h, if_pos h]
    rfl
  · rw [beq_dvd_f (m := Nat.mul p a) h, if_neg h, bsel_eq, if_neg (by simp)]
    show pz (p * a) + newSum s p L = Pz (p * a) + newSum s p L
    rw [pz_eq _ hpa]

theorem ndA_props (s p : Nat) (E : List Nat) (hp : 0 < p) (hE : ∀ x ∈ E, x ∣ s) (hs : 0 < s)
    (hsp : s * p < 10000000) :
    ∀ L : List Nat, L.Nodup → (∀ a ∈ L, a ∣ s) →
    ((ndA s p E L).Nodup ↔ E.Nodup) ∧ (∀ x, x ∈ ndA s p E L ↔ x ∈ E ∨ ∃ a ∈ L, ¬ (p * a ∣ s) ∧ x = p * a) ∧
      lsum Pz (ndA s p E L) = lsum Pz E + newSum s p L := by
  intro L
  induction L with
  | nil =>
    intro _ _
    refine ⟨Iff.rfl, fun x => ?_, rfl⟩
    simp only [List.not_mem_nil, false_and, exists_const, or_false]
    exact Iff.rfl
  | cons a L ih =>
    intro hn hL
    rw [List.nodup_cons] at hn
    obtain ⟨ih1, ih2, ih3⟩ := ih hn.2 (fun b hb => hL b (List.mem_cons_of_mem a hb))
    have ha : a ∣ s := hL a List.mem_cons_self
    have hpa : p * a < 10000000 := lt_of_le_of_lt (by rw [mul_comm s p]; exact Nat.mul_le_mul_left p (Nat.le_of_dvd hs ha)) hsp
    rw [ndA_cons, newSum_cons s p a L hpa]
    by_cases hd : p * a ∣ s
    · rw [if_pos hd, if_pos hd, Nat.zero_add]
      refine ⟨ih1, fun x => ?_, ih3⟩
      rw [ih2 x]
      constructor
      · rintro (h | ⟨b, hb, h1, h2⟩)
        · exact Or.inl h
        · exact Or.inr ⟨b, List.mem_cons_of_mem a hb, h1, h2⟩
      · rintro (h | ⟨b, hb, h1, h2⟩)
        · exact Or.inl h
        · rcases List.mem_cons.mp hb with rfl | hb
          · exact absurd hd h1
          · exact Or.inr ⟨b, hb, h1, h2⟩
    · rw [if_neg hd, if_neg hd]
      refine ⟨?_, fun x => ?_, ?_⟩
      · rw [List.nodup_cons, ih1]
        refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
        intro hm
        rcases (ih2 _).mp hm with hm | ⟨b, hb, _, hb2⟩
        · exact hd (hE _ hm)
        · have : a = b := Nat.eq_of_mul_eq_mul_left hp hb2
          exact hn.1 (this ▸ hb)
      · rw [List.mem_cons, ih2 x]
        constructor
        · rintro (h | h | ⟨b, hb, h1, h2⟩)
          · exact Or.inr ⟨a, List.mem_cons_self, hd, h⟩
          · exact Or.inl h
          · exact Or.inr ⟨b, List.mem_cons_of_mem a hb, h1, h2⟩
        · rintro (h | ⟨b, hb, h1, h2⟩)
          · exact Or.inr (Or.inl h)
          · rcases List.mem_cons.mp hb with rfl | hb
            · exact Or.inl h2
            · exact Or.inr (Or.inr ⟨b, hb, h1, h2⟩)
      · rw [lsum_cons, ih3]
        omega

theorem inv_step (s p : Nat) (D : List Nat) (dsum : Nat) (hI : Inv s D dsum) (hp : p.Prime)
    (hsp : s * p < 10000000) : Inv (s * p) (newDs s p D) (dsum + newSum s p D) := by
  obtain ⟨hs, hn, hm, hsum⟩ := hI
  have hE : ∀ x ∈ D, x ∣ s := fun x hx => (hm x).mp hx
  obtain ⟨n1, n2, n3⟩ := ndA_props s p D hp.pos hE hs hsp D hn hE
  refine ⟨Nat.mul_pos hs hp.pos, ?_, fun d => ?_, ?_⟩
  · rw [newDs_eq, n1]; exact hn
  · rw [newDs_eq, n2 d]
    constructor
    · rintro (h | ⟨a, ha, -, rfl⟩)
      · exact Dvd.dvd.mul_right ((hm d).mp h) p
      · rw [mul_comm p a]; exact mul_dvd_mul_right ((hm a).mp ha) p
    · intro hd
      by_cases hds : d ∣ s
      · left; exact (hm d).mpr hds
      · right
        have hpd : p ∣ d := by
          by_contra hpd
          have hc : Nat.Coprime d p := ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpd).symm
          exact hds (hc.dvd_of_dvd_mul_right hd)
        obtain ⟨a, rfl⟩ := hpd
        refine ⟨a, (hm a).mpr ?_, hds, rfl⟩
        have : p * a ∣ p * s := by rw [mul_comm p s]; exact hd
        exact Nat.dvd_of_mul_dvd_mul_left hp.pos this
  · rw [newDs_eq, n3, hsum]

def Cov (N T s lo : Nat) : Prop :=
  ∀ t, 1 < t → (∀ q, q.Prime → q ∣ t → lo ≤ q) → s * t ≤ N → dps (s * t) < T

theorem cov_of (N T s lo dsum : Nat) (D : List Nat) (hN : N < 10000000) (hI : Inv s D dsum)
    (hl : leaf N T s lo dsum D = true)
    (hk : ∀ m, m.Prime → lo ≤ m → s * (m * m) ≤ N → Cov N T (s * m) m) : Cov N T s lo := by
  intro t ht hq hst
  have hm := Nat.minFac_prime (by omega : t ≠ 1)
  have hlo := hq _ hm (Nat.minFac_dvd t)
  by_cases htp : t.Prime
  · exact leaf_sound N T s lo dsum D hN hI hl t htp (hq t htp dvd_rfl) hst
  · have hsq : t.minFac ^ 2 ≤ t := Nat.minFac_sq_le_self (by omega) htp
    obtain ⟨t', ht'⟩ := Nat.minFac_dvd t
    have ht'1 : 1 < t' := by
      rcases Nat.lt_or_ge 1 t' with h | h
      · exact h
      · interval_cases t'
        · omega
        · rw [Nat.mul_one] at ht'
          exact absurd (ht' ▸ hm) htp
    have hmm : t.minFac * t.minFac ≤ t := by rw [← pow_two]; exact hsq
    have hsm : s * (t.minFac * t.minFac) ≤ N := le_trans (Nat.mul_le_mul_left s hmm) hst
    have hc := hk _ hm hlo hsm t' ht'1
      (fun q hq' hqd => Nat.minFac_le_of_dvd hq'.two_le (by rw [ht']; exact Dvd.dvd.mul_left hqd _))
      (by rw [mul_assoc, ← ht']; exact hst)
    rw [ht', ← mul_assoc]
    exact hc

theorem node_succ (N T f s : Nat) (D : List Nat) (dsum lo : Nat) : node N T (f+1) s D dsum lo =
    band (leaf N T s lo dsum D) (band (Nat.blt N (s * ((lo + 2 ^ dsel N s lo) * (lo + 2 ^ dsel N s lo))))
      (rangeAll (kidG (node N T f) N s D dsum) (dsel N s lo) lo)) := rfl

theorem rangeAll_succ (F : Nat → Bool) (d lo : Nat) :
    rangeAll F (d+1) lo = band (rangeAll F d lo) (rangeAll F d (lo + 2 ^ d)) := rfl

theorem rangeAll_sound (F : Nat → Bool) : ∀ d lo, rangeAll F d lo = true → ∀ x, lo ≤ x → x < lo + 2 ^ d → F x = true := by
  intro d
  induction d with
  | zero =>
    intro lo h x h1 h2
    have : x = lo := by rw [pow_zero] at h2; omega
    subst this
    exact h
  | succ d ih =>
    intro lo h x h1 h2
    rw [rangeAll_succ, band_t] at h
    rw [pow_succ] at h2
    by_cases hx : x < lo + 2 ^ d
    · exact ih lo h.1 x h1 hx
    · exact ih (lo + 2 ^ d) h.2 x (by omega) (by omega)

theorem rangeL_succ (F : Nat → Bool) (n x : Nat) : rangeL F (n+1) x = band (F x) (rangeL F n (x+1)) := rfl

theorem rangeL_sound (F : Nat → Bool) : ∀ n x, rangeL F n x = true → ∀ y, x ≤ y → y < x + n → F y = true := by
  intro n
  induction n with
  | zero => intro x _ y h1 h2; omega
  | succ n ih =>
    intro x h y h1 h2
    rw [rangeL_succ, band_t] at h
    by_cases hy : y = x
    · rw [hy]; exact h.1
    · exact ih (x+1) h.2 y (by omega) (by omega)

theorem kid_sound (g : Nat → List Nat → Nat → Nat → Bool) (N s : Nat) (D : List Nat) (dsum p : Nat)
    (h : kidG g N s D dsum p = true) (hsp : s * (p * p) ≤ N) (hp : p.Prime) :
    g (s * p) (newDs s p D) (dsum + newSum s p D) p = true := by
  unfold kidG at h
  rw [bor_t, bor_t] at h
  rcases h with h | h | h
  · rw [blt_t] at h
    exact absurd h (by show ¬ N < s * (p * p); omega)
  · exact absurd hp (hasDiv_sound p h)
  · exact h

theorem sp_lt (N s p : Nat) (hN : N < 10000000) (hsp : s * (p * p) ≤ N) : s * p < 10000000 := by
  rcases Nat.eq_zero_or_pos p with h | h
  · subst h; omega
  · exact lt_of_le_of_lt (le_trans (Nat.mul_le_mul_left s (Nat.le_mul_of_pos_right p h)) hsp) hN

theorem node_sound (N T : Nat) (hN : N < 10000000) :
    ∀ f s D dsum lo, Inv s D dsum → node N T f s D dsum lo = true → Cov N T s lo := by
  intro f
  induction f with
  | zero =>
    intro s D dsum lo _ h
    have e : node N T 0 s D dsum lo = false := rfl
    rw [e] at h
    exact absurd h (by simp)
  | succ f ih =>
    intro s D dsum lo hI h
    rw [node_succ, band_t, band_t, blt_t] at h
    obtain ⟨hl, hcut, hr⟩ := h
    apply cov_of N T s lo dsum D hN hI hl
    intro m hm hlo hsm
    have hlt : m < lo + 2 ^ dsel N s lo := by
      by_contra hc
      replace hc := Nat.le_of_not_lt hc
      have h1 : (lo + 2 ^ dsel N s lo) * (lo + 2 ^ dsel N s lo) ≤ m * m := Nat.mul_le_mul hc hc
      have h2 := Nat.mul_le_mul_left s h1
      omega
    have hk := rangeAll_sound _ _ _ hr m hlo hlt
    exact ih _ _ _ _ (inv_step s m D dsum hI hm (sp_lt N s m hN hsm)) (kid_sound _ N s D dsum m hk hsm hm)

def InvS (st : Nat × List Nat × Nat) : Prop := Inv st.1 st.2.1 st.2.2

def KR (N T s a b : Nat) : Prop :=
  ∀ p, p.Prime → a ≤ p → p < b → s * (p * p) ≤ N → Cov N T (s * p) p

theorem KR_range (N T : Nat) (st : Nat × List Nat × Nat) (n a b : Nat) (hN : N < 10000000) (hab : a + n = b)
    (h : rangeL (kidG (node N T 24) N st.1 st.2.1 st.2.2) n a = true) (hI : InvS st) : KR N T st.1 a b := by
  intro p hp h1 h2 hsp
  have hk := rangeL_sound _ n a h p h1 (by omega)
  exact node_sound N T hN 24 _ _ _ p (inv_step _ p _ _ hI hp (sp_lt N _ p hN hsp))
    (kid_sound _ N _ _ _ p hk hsp hp)

theorem KR_trans (N T s a b c : Nat) (h1 : KR N T s a b) (h2 : KR N T s b c) : KR N T s a c := by
  intro p hp ha hc hsp
  by_cases hb : p < b
  · exact h1 p hp ha hb hsp
  · exact h2 p hp (by omega) hc hsp

theorem KR_nil (N T s a : Nat) : KR N T s a a := fun p _ h1 h2 _ => absurd h2 (by omega)

theorem stOf_snoc (fs : List Nat) (p : Nat) : stOf (fs ++ [p]) = stepSt (stOf fs) p := by
  unfold stOf
  rw [List.foldl_append]
  rfl

theorem KR_heavy (N T : Nat) (fs : List Nat) (p q : Nat) (hN : N < 10000000) (hq : p + 1 = q)
    (hc : InvS (stOf (fs ++ [p])) → Cov N T (stOf (fs ++ [p])).1 p) (hI : InvS (stOf fs)) :
    KR N T (stOf fs).1 p q := by
  intro r hr h1 h2 hsp
  have hrp : r = p := by omega
  subst hrp
  rw [stOf_snoc] at hc
  exact hc (inv_step _ r _ _ hI hr (sp_lt N _ r hN hsp))

theorem cov_split (N T lo b : Nat) (st : Nat × List Nat × Nat) (hN : N < 10000000) (hI : InvS st)
    (hL : band (leaf N T st.1 lo st.2.2 st.2.1) (Nat.blt N (Nat.mul st.1 (Nat.mul b b))) = true)
    (hK : KR N T st.1 lo b) : Cov N T st.1 lo := by
  rw [band_t, blt_t] at hL
  apply cov_of N T st.1 lo st.2.2 st.2.1 hN hI hL.1
  intro m hm hlo hsm
  have hcut : N < st.1 * (b * b) := hL.2
  have hmb : m < b := by
    by_contra hc
    replace hc := Nat.le_of_not_lt hc
    have h1 : b * b ≤ m * m := Nat.mul_le_mul hc hc
    have h2 := Nat.mul_le_mul_left st.1 h1
    omega
  exact hK m hm hlo hmb hsm

theorem inv_nil : InvS (stOf []) := by
  refine ⟨Nat.one_pos, List.nodup_singleton 1, fun d => ?_, ?_⟩
  · show d ∈ [1] ↔ d ∣ 1
    rw [List.mem_singleton, Nat.dvd_one]
  · show 1 = Pz 1 + 0
    simp [Pz]

theorem dps_one : dps 1 = 1 := by simp [dps, Pz]

theorem final (n N T : Nat) (hn : n = N + 1) (hN : N < 10000000) (hT : T ≤ dps n) (hT1 : 1 < T)
    (hC : Cov N T (stOf []).1 2) : OMA.S_oeis_a093811.recordAt n := by
  refine ⟨by omega, fun m hm0 hmn => ?_⟩
  show dps m < dps n
  rcases Nat.lt_or_ge 1 m with h | h
  · have := hC m h (fun q hq _ => hq.two_le) (by show 1 * m ≤ N; omega)
    rw [show (stOf []).1 * m = m from Nat.one_mul m] at this
    omega
  · have : m = 1 := by omega
    subst this
    rw [dps_one]
    omega

def L5_0 : band (leaf 99997 78732 (stOf [2, 2]).1 2 (stOf [2, 2]).2.2 (stOf [2, 2]).2.1) (Nat.blt 99997 (Nat.mul (stOf [2, 2]).1 (Nat.mul 159 159))) = true := by decide +kernel
def R5_1 : rangeL (kidG (node 99997 78732 24) 99997 (stOf [2, 2]).1 (stOf [2, 2]).2.1 (stOf [2, 2]).2.2) 3 2 = true := by decide +kernel
def R5_2 : rangeL (kidG (node 99997 78732 24) 99997 (stOf [2, 2]).1 (stOf [2, 2]).2.1 (stOf [2, 2]).2.2) 154 5 = true := by decide +kernel
def L5_3 : band (leaf 99997 78732 (stOf [2]).1 2 (stOf [2]).2.2 (stOf [2]).2.1) (Nat.blt 99997 (Nat.mul (stOf [2]).1 (Nat.mul 224 224))) = true := by decide +kernel
def R5_4 : rangeL (kidG (node 99997 78732 24) 99997 (stOf [2]).1 (stOf [2]).2.1 (stOf [2]).2.2) 221 3 = true := by decide +kernel
def L5_5 : band (leaf 99997 78732 (stOf []).1 2 (stOf []).2.2 (stOf []).2.1) (Nat.blt 99997 (Nat.mul (stOf []).1 (Nat.mul 317 317))) = true := by decide +kernel
def R5_6 : rangeL (kidG (node 99997 78732 24) 99997 (stOf []).1 (stOf []).2.1 (stOf []).2.2) 314 3 = true := by decide +kernel
def L6_0 : band (leaf 999997 708588 (stOf [2, 2, 2, 2, 2, 2]).1 2 (stOf [2, 2, 2, 2, 2, 2]).2.2 (stOf [2, 2, 2, 2, 2, 2]).2.1) (Nat.blt 999997 (Nat.mul (stOf [2, 2, 2, 2, 2, 2]).1 (Nat.mul 125 125))) = true := by decide +kernel
def R6_1 : rangeL (kidG (node 999997 708588 24) 999997 (stOf [2, 2, 2, 2, 2, 2]).1 (stOf [2, 2, 2, 2, 2, 2]).2.1 (stOf [2, 2, 2, 2, 2, 2]).2.2) 1 2 = true := by decide +kernel
def R6_2 : rangeL (kidG (node 999997 708588 24) 999997 (stOf [2, 2, 2, 2, 2, 2]).1 (stOf [2, 2, 2, 2, 2, 2]).2.1 (stOf [2, 2, 2, 2, 2, 2]).2.2) 122 3 = true := by decide +kernel
def L6_3 : band (leaf 999997 708588 (stOf [2, 2, 2, 2, 2]).1 2 (stOf [2, 2, 2, 2, 2]).2.2 (stOf [2, 2, 2, 2, 2]).2.1) (Nat.blt 999997 (Nat.mul (stOf [2, 2, 2, 2, 2]).1 (Nat.mul 177 177))) = true := by decide +kernel
def R6_4 : rangeL (kidG (node 999997 708588 24) 999997 (stOf [2, 2, 2, 2, 2]).1 (stOf [2, 2, 2, 2, 2]).2.1 (stOf [2, 2, 2, 2, 2]).2.2) 174 3 = true := by decide +kernel
def L6_5 : band (leaf 999997 708588 (stOf [2, 2, 2, 2]).1 2 (stOf [2, 2, 2, 2]).2.2 (stOf [2, 2, 2, 2]).2.1) (Nat.blt 999997 (Nat.mul (stOf [2, 2, 2, 2]).1 (Nat.mul 250 250))) = true := by decide +kernel
def R6_6 : rangeL (kidG (node 999997 708588 24) 999997 (stOf [2, 2, 2, 2]).1 (stOf [2, 2, 2, 2]).2.1 (stOf [2, 2, 2, 2]).2.2) 4 3 = true := by decide +kernel
def R6_7 : rangeL (kidG (node 999997 708588 24) 999997 (stOf [2, 2, 2, 2]).1 (stOf [2, 2, 2, 2]).2.1 (stOf [2, 2, 2, 2]).2.2) 243 7 = true := by decide +kernel
def L6_8 : band (leaf 999997 708588 (stOf [2, 2, 2, 3]).1 3 (stOf [2, 2, 2, 3]).2.2 (stOf [2, 2, 2, 3]).2.1) (Nat.blt 999997 (Nat.mul (stOf [2, 2, 2, 3]).1 (Nat.mul 205 205))) = true := by decide +kernel
def R6_9 : rangeL (kidG (node 999997 708588 24) 999997 (stOf [2, 2, 2, 3]).1 (stOf [2, 2, 2, 3]).2.1 (stOf [2, 2, 2, 3]).2.2) 16 3 = true := by decide +kernel
def R6_10 : rangeL (kidG (node 999997 708588 24) 999997 (stOf [2, 2, 2, 3]).1 (stOf [2, 2, 2, 3]).2.1 (stOf [2, 2, 2, 3]).2.2) 186 19 = true := by decide +kernel
def L6_11 : band (leaf 999997 708588 (stOf [2, 2, 2]).1 2 (stOf [2, 2, 2]).2.2 (stOf [2, 2, 2]).2.1) (Nat.blt 999997 (Nat.mul (stOf [2, 2, 2]).1 (Nat.mul 354 354))) = true := by decide +kernel
def R6_12 : rangeL (kidG (node 999997 708588 24) 999997 (stOf [2, 2, 2]).1 (stOf [2, 2, 2]).2.1 (stOf [2, 2, 2]).2.2) 350 4 = true := by decide +kernel
def L6_13 : band (leaf 999997 708588 (stOf [2, 2, 3]).1 3 (stOf [2, 2, 3]).2.2 (stOf [2, 2, 3]).2.1) (Nat.blt 999997 (Nat.mul (stOf [2, 2, 3]).1 (Nat.mul 289 289))) = true := by decide +kernel
def R6_14 : rangeL (kidG (node 999997 708588 24) 999997 (stOf [2, 2, 3]).1 (stOf [2, 2, 3]).2.1 (stOf [2, 2, 3]).2.2) 2 3 = true := by decide +kernel
def R6_15 : rangeL (kidG (node 999997 708588 24) 999997 (stOf [2, 2, 3]).1 (stOf [2, 2, 3]).2.1 (stOf [2, 2, 3]).2.2) 284 5 = true := by decide +kernel
def L6_16 : band (leaf 999997 708588 (stOf [2, 2]).1 2 (stOf [2, 2]).2.2 (stOf [2, 2]).2.1) (Nat.blt 999997 (Nat.mul (stOf [2, 2]).1 (Nat.mul 500 500))) = true := by decide +kernel
def R6_17 : rangeL (kidG (node 999997 708588 24) 999997 (stOf [2, 2]).1 (stOf [2, 2]).2.1 (stOf [2, 2]).2.2) 496 4 = true := by decide +kernel
def L6_18 : band (leaf 999997 708588 (stOf [2, 3]).1 3 (stOf [2, 3]).2.2 (stOf [2, 3]).2.1) (Nat.blt 999997 (Nat.mul (stOf [2, 3]).1 (Nat.mul 409 409))) = true := by decide +kernel
def R6_19 : rangeL (kidG (node 999997 708588 24) 999997 (stOf [2, 3]).1 (stOf [2, 3]).2.1 (stOf [2, 3]).2.2) 2 3 = true := by decide +kernel
def R6_20 : rangeL (kidG (node 999997 708588 24) 999997 (stOf [2, 3]).1 (stOf [2, 3]).2.1 (stOf [2, 3]).2.2) 404 5 = true := by decide +kernel
def L6_21 : band (leaf 999997 708588 (stOf [2]).1 2 (stOf [2]).2.2 (stOf [2]).2.1) (Nat.blt 999997 (Nat.mul (stOf [2]).1 (Nat.mul 708 708))) = true := by decide +kernel
def R6_22 : rangeL (kidG (node 999997 708588 24) 999997 (stOf [2]).1 (stOf [2]).2.1 (stOf [2]).2.2) 704 4 = true := by decide +kernel
def L6_23 : band (leaf 999997 708588 (stOf [3]).1 3 (stOf [3]).2.2 (stOf [3]).2.1) (Nat.blt 999997 (Nat.mul (stOf [3]).1 (Nat.mul 578 578))) = true := by decide +kernel
def R6_24 : rangeL (kidG (node 999997 708588 24) 999997 (stOf [3]).1 (stOf [3]).2.1 (stOf [3]).2.2) 4 3 = true := by decide +kernel
def R6_25 : rangeL (kidG (node 999997 708588 24) 999997 (stOf [3]).1 (stOf [3]).2.1 (stOf [3]).2.2) 571 7 = true := by decide +kernel
def L6_26 : band (leaf 999997 708588 (stOf []).1 2 (stOf []).2.2 (stOf []).2.1) (Nat.blt 999997 (Nat.mul (stOf []).1 (Nat.mul 1000 1000))) = true := by decide +kernel
def R6_27 : rangeL (kidG (node 999997 708588 24) 999997 (stOf []).1 (stOf []).2.1 (stOf []).2.2) 996 4 = true := by decide +kernel
def L7_0 : band (leaf 9999997 6377292 (stOf [2, 2, 2, 2, 2, 2, 2, 2, 2, 2]).1 2 (stOf [2, 2, 2, 2, 2, 2, 2, 2, 2, 2]).2.2 (stOf [2, 2, 2, 2, 2, 2, 2, 2, 2, 2]).2.1) (Nat.blt 9999997 (Nat.mul (stOf [2, 2, 2, 2, 2, 2, 2, 2, 2, 2]).1 (Nat.mul 99 99))) = true := by decide +kernel
def R7_1 : rangeL (kidG (node 9999997 6377292 24) 9999997 (stOf [2, 2, 2, 2, 2, 2, 2, 2, 2, 2]).1 (stOf [2, 2, 2, 2, 2, 2, 2, 2, 2, 2]).2.1 (stOf [2, 2, 2, 2, 2, 2, 2, 2, 2, 2]).2.2) 5 2 = true := by decide +kernel
def R7_2 : rangeL (kidG (node 9999997 6377292 24) 9999997 (stOf [2, 2, 2, 2, 2, 2, 2, 2, 2, 2]).1 (stOf [2, 2, 2, 2, 2, 2, 2, 2, 2, 2]).2.1 (stOf [2, 2, 2, 2, 2, 2, 2, 2, 2, 2]).2.2) 92 7 = true := by decide +kernel
def L7_3 : band (leaf 9999997 6377292 (stOf [2, 2, 2, 2, 2, 2, 2, 2, 2]).1 2 (stOf [2, 2, 2, 2, 2, 2, 2, 2, 2]).2.2 (stOf [2, 2, 2, 2, 2, 2, 2, 2, 2]).2.1) (Nat.blt 9999997 (Nat.mul (stOf [2, 2, 2, 2, 2, 2, 2, 2, 2]).1 (Nat.mul 140 140))) = true := by decide +kernel
def R7_4 : rangeL (kidG (node 9999997 6377292 24) 9999997 (stOf [2, 2, 2, 2, 2, 2, 2, 2, 2]).1 (stOf [2, 2, 2, 2, 2, 2, 2, 2, 2]).2.1 (stOf [2, 2, 2, 2, 2, 2, 2, 2, 2]).2.2) 137 3 = true := by decide +kernel
def L7_5 : band (leaf 9999997 6377292 (stOf [2, 2, 2, 2, 2, 2, 2, 2]).1 2 (stOf [2, 2, 2, 2, 2, 2, 2, 2]).2.2 (stOf [2, 2, 2, 2, 2, 2, 2, 2]).2.1) (Nat.blt 9999997 (Nat.mul (stOf [2, 2, 2, 2, 2, 2, 2, 2]).1 (Nat.mul 198 198))) = true := by decide +kernel
def R7_6 : rangeL (kidG (node 9999997 6377292 24) 9999997 (stOf [2, 2, 2, 2, 2, 2, 2, 2]).1 (stOf [2, 2, 2, 2, 2, 2, 2, 2]).2.1 (stOf [2, 2, 2, 2, 2, 2, 2, 2]).2.2) 4 3 = true := by decide +kernel
def R7_7 : rangeL (kidG (node 9999997 6377292 24) 9999997 (stOf [2, 2, 2, 2, 2, 2, 2, 2]).1 (stOf [2, 2, 2, 2, 2, 2, 2, 2]).2.1 (stOf [2, 2, 2, 2, 2, 2, 2, 2]).2.2) 191 7 = true := by decide +kernel
def L7_8 : band (leaf 9999997 6377292 (stOf [2, 2, 2, 2, 2, 2, 2, 3]).1 3 (stOf [2, 2, 2, 2, 2, 2, 2, 3]).2.2 (stOf [2, 2, 2, 2, 2, 2, 2, 3]).2.1) (Nat.blt 9999997 (Nat.mul (stOf [2, 2, 2, 2, 2, 2, 2, 3]).1 (Nat.mul 162 162))) = true := by decide +kernel
def R7_9 : rangeL (kidG (node 9999997 6377292 24) 9999997 (stOf [2, 2, 2, 2, 2, 2, 2, 3]).1 (stOf [2, 2, 2, 2, 2, 2, 2, 3]).2.1 (stOf [2, 2, 2, 2, 2, 2, 2, 3]).2.2) 4 3 = true := by decide +kernel
def R7_10 : rangeL (kidG (node 9999997 6377292 24) 9999997 (stOf [2, 2, 2, 2, 2, 2, 2, 3]).1 (stOf [2, 2, 2, 2, 2, 2, 2, 3]).2.1 (stOf [2, 2, 2, 2, 2, 2, 2, 3]).2.2) 155 7 = true := by decide +kernel
def L7_11 : band (leaf 9999997 6377292 (stOf [2, 2, 2, 2, 2, 2, 2]).1 2 (stOf [2, 2, 2, 2, 2, 2, 2]).2.2 (stOf [2, 2, 2, 2, 2, 2, 2]).2.1) (Nat.blt 9999997 (Nat.mul (stOf [2, 2, 2, 2, 2, 2, 2]).1 (Nat.mul 280 280))) = true := by decide +kernel
def R7_12 : rangeL (kidG (node 9999997 6377292 24) 9999997 (stOf [2, 2, 2, 2, 2, 2, 2]).1 (stOf [2, 2, 2, 2, 2, 2, 2]).2.1 (stOf [2, 2, 2, 2, 2, 2, 2]).2.2) 276 4 = true := by decide +kernel
def L7_13 : band (leaf 9999997 6377292 (stOf [2, 2, 2, 2, 2, 2, 3, 3]).1 3 (stOf [2, 2, 2, 2, 2, 2, 3, 3]).2.2 (stOf [2, 2, 2, 2, 2, 2, 3, 3]).2.1) (Nat.blt 9999997 (Nat.mul (stOf [2, 2, 2, 2, 2, 2, 3, 3]).1 (Nat.mul 132 132))) = true := by decide +kernel
def R7_14 : rangeL (kidG (node 9999997 6377292 24) 9999997 (stOf [2, 2, 2, 2, 2, 2, 3, 3]).1 (stOf [2, 2, 2, 2, 2, 2, 3, 3]).2.1 (stOf [2, 2, 2, 2, 2, 2, 3, 3]).2.2) 50 3 = true := by decide +kernel
def R7_15 : rangeL (kidG (node 9999997 6377292 24) 9999997 (stOf [2, 2, 2, 2, 2, 2, 3, 3]).1 (stOf [2, 2, 2, 2, 2, 2, 3, 3]).2.1 (stOf [2, 2, 2, 2, 2, 2, 3, 3]).2.2) 79 53 = true := by decide +kernel
def L7_16 : band (leaf 9999997 6377292 (stOf [2, 2, 2, 2, 2, 2, 3]).1 3 (stOf [2, 2, 2, 2, 2, 2, 3]).2.2 (stOf [2, 2, 2, 2, 2, 2, 3]).2.1) (Nat.blt 9999997 (Nat.mul (stOf [2, 2, 2, 2, 2, 2, 3]).1 (Nat.mul 229 229))) = true := by decide +kernel
def R7_17 : rangeL (kidG (node 9999997 6377292 24) 9999997 (stOf [2, 2, 2, 2, 2, 2, 3]).1 (stOf [2, 2, 2, 2, 2, 2, 3]).2.1 (stOf [2, 2, 2, 2, 2, 2, 3]).2.2) 225 4 = true := by decide +kernel
def L7_18 : band (leaf 9999997 6377292 (stOf [2, 2, 2, 2, 2, 2]).1 2 (stOf [2, 2, 2, 2, 2, 2]).2.2 (stOf [2, 2, 2, 2, 2, 2]).2.1) (Nat.blt 9999997 (Nat.mul (stOf [2, 2, 2, 2, 2, 2]).1 (Nat.mul 396 396))) = true := by decide +kernel
def R7_19 : rangeL (kidG (node 9999997 6377292 24) 9999997 (stOf [2, 2, 2, 2, 2, 2]).1 (stOf [2, 2, 2, 2, 2, 2]).2.1 (stOf [2, 2, 2, 2, 2, 2]).2.2) 235 4 = true := by decide +kernel
def R7_20 : rangeL (kidG (node 9999997 6377292 24) 9999997 (stOf [2, 2, 2, 2, 2, 2]).1 (stOf [2, 2, 2, 2, 2, 2]).2.1 (stOf [2, 2, 2, 2, 2, 2]).2.2) 157 239 = true := by decide +kernel
def L7_21 : band (leaf 9999997 6377292 (stOf [2, 2, 2, 2, 2, 3, 3]).1 3 (stOf [2, 2, 2, 2, 2, 3, 3]).2.2 (stOf [2, 2, 2, 2, 2, 3, 3]).2.1) (Nat.blt 9999997 (Nat.mul (stOf [2, 2, 2, 2, 2, 3, 3]).1 (Nat.mul 187 187))) = true := by decide +kernel
def R7_22 : rangeL (kidG (node 9999997 6377292 24) 9999997 (stOf [2, 2, 2, 2, 2, 3, 3]).1 (stOf [2, 2, 2, 2, 2, 3, 3]).2.1 (stOf [2, 2, 2, 2, 2, 3, 3]).2.2) 2 3 = true := by decide +kernel
def R7_23 : rangeL (kidG (node 9999997 6377292 24) 9999997 (stOf [2, 2, 2, 2, 2, 3, 3]).1 (stOf [2, 2, 2, 2, 2, 3, 3]).2.1 (stOf [2, 2, 2, 2, 2, 3, 3]).2.2) 182 5 = true := by decide +kernel
def L7_24 : band (leaf 9999997 6377292 (stOf [2, 2, 2, 2, 2, 3]).1 3 (stOf [2, 2, 2, 2, 2, 3]).2.2 (stOf [2, 2, 2, 2, 2, 3]).2.1) (Nat.blt 9999997 (Nat.mul (stOf [2, 2, 2, 2, 2, 3]).1 (Nat.mul 323 323))) = true := by decide +kernel
def R7_25 : rangeL (kidG (node 9999997 6377292 24) 9999997 (stOf [2, 2, 2, 2, 2, 3]).1 (stOf [2, 2, 2, 2, 2, 3]).2.1 (stOf [2, 2, 2, 2, 2, 3]).2.2) 7 4 = true := by decide +kernel
def R7_26 : rangeL (kidG (node 9999997 6377292 24) 9999997 (stOf [2, 2, 2, 2, 2, 3]).1 (stOf [2, 2, 2, 2, 2, 3]).2.1 (stOf [2, 2, 2, 2, 2, 3]).2.2) 312 11 = true := by decide +kernel
def L7_27 : band (leaf 9999997 6377292 (stOf [2, 2, 2, 2, 2]).1 2 (stOf [2, 2, 2, 2, 2]).2.2 (stOf [2, 2, 2, 2, 2]).2.1) (Nat.blt 9999997 (Nat.mul (stOf [2, 2, 2, 2, 2]).1 (Nat.mul 560 560))) = true := by decide +kernel
def R7_28 : rangeL (kidG (node 9999997 6377292 24) 9999997 (stOf [2, 2, 2, 2, 2]).1 (stOf [2, 2, 2, 2, 2]).2.1 (stOf [2, 2, 2, 2, 2]).2.2) 7 4 = true := by decide +kernel
def R7_29 : rangeL (kidG (node 9999997 6377292 24) 9999997 (stOf [2, 2, 2, 2, 2]).1 (stOf [2, 2, 2, 2, 2]).2.1 (stOf [2, 2, 2, 2, 2]).2.2) 549 11 = true := by decide +kernel
def L7_30 : band (leaf 9999997 6377292 (stOf [2, 2, 2, 2, 3, 3, 3]).1 3 (stOf [2, 2, 2, 2, 3, 3, 3]).2.2 (stOf [2, 2, 2, 2, 3, 3, 3]).2.1) (Nat.blt 9999997 (Nat.mul (stOf [2, 2, 2, 2, 3, 3, 3]).1 (Nat.mul 153 153))) = true := by decide +kernel
def R7_31 : rangeL (kidG (node 9999997 6377292 24) 9999997 (stOf [2, 2, 2, 2, 3, 3, 3]).1 (stOf [2, 2, 2, 2, 3, 3, 3]).2.1 (stOf [2, 2, 2, 2, 3, 3, 3]).2.2) 8 3 = true := by decide +kernel
def R7_32 : rangeL (kidG (node 9999997 6377292 24) 9999997 (stOf [2, 2, 2, 2, 3, 3, 3]).1 (stOf [2, 2, 2, 2, 3, 3, 3]).2.1 (stOf [2, 2, 2, 2, 3, 3, 3]).2.2) 142 11 = true := by decide +kernel
def L7_33 : band (leaf 9999997 6377292 (stOf [2, 2, 2, 2, 3, 3]).1 3 (stOf [2, 2, 2, 2, 3, 3]).2.2 (stOf [2, 2, 2, 2, 3, 3]).2.1) (Nat.blt 9999997 (Nat.mul (stOf [2, 2, 2, 2, 3, 3]).1 (Nat.mul 264 264))) = true := by decide +kernel
def R7_34 : rangeL (kidG (node 9999997 6377292 24) 9999997 (stOf [2, 2, 2, 2, 3, 3]).1 (stOf [2, 2, 2, 2, 3, 3]).2.1 (stOf [2, 2, 2, 2, 3, 3]).2.2) 9 4 = true := by decide +kernel
def R7_35 : rangeL (kidG (node 9999997 6377292 24) 9999997 (stOf [2, 2, 2, 2, 3, 3]).1 (stOf [2, 2, 2, 2, 3, 3]).2.1 (stOf [2, 2, 2, 2, 3, 3]).2.2) 251 13 = true := by decide +kernel
def L7_36 : band (leaf 9999997 6377292 (stOf [2, 2, 2, 2, 3]).1 3 (stOf [2, 2, 2, 2, 3]).2.2 (stOf [2, 2, 2, 2, 3]).2.1) (Nat.blt 9999997 (Nat.mul (stOf [2, 2, 2, 2, 3]).1 (Nat.mul 457 457))) = true := by decide +kernel
def R7_37 : rangeL (kidG (node 9999997 6377292 24) 9999997 (stOf [2, 2, 2, 2, 3]).1 (stOf [2, 2, 2, 2, 3]).2.1 (stOf [2, 2, 2, 2, 3]).2.2) 3 4 = true := by decide +kernel
def R7_38 : rangeL (kidG (node 9999997 6377292 24) 9999997 (stOf [2, 2, 2, 2, 3]).1 (stOf [2, 2, 2, 2, 3]).2.1 (stOf [2, 2, 2, 2, 3]).2.2) 10 7 = true := by decide +kernel
def R7_39 : rangeL (kidG (node 9999997 6377292 24) 9999997 (stOf [2, 2, 2, 2, 3]).1 (stOf [2, 2, 2, 2, 3]).2.1 (stOf [2, 2, 2, 2, 3]).2.2) 440 17 = true := by decide +kernel
def L7_40 : band (leaf 9999997 6377292 (stOf [2, 2, 2, 2]).1 2 (stOf [2, 2, 2, 2]).2.2 (stOf [2, 2, 2, 2]).2.1) (Nat.blt 9999997 (Nat.mul (stOf [2, 2, 2, 2]).1 (Nat.mul 791 791))) = true := by decide +kernel
def R7_41 : rangeL (kidG (node 9999997 6377292 24) 9999997 (stOf [2, 2, 2, 2]).1 (stOf [2, 2, 2, 2]).2.1 (stOf [2, 2, 2, 2]).2.2) 3 4 = true := by decide +kernel
def R7_42 : rangeL (kidG (node 9999997 6377292 24) 9999997 (stOf [2, 2, 2, 2]).1 (stOf [2, 2, 2, 2]).2.1 (stOf [2, 2, 2, 2]).2.2) 12 7 = true := by decide +kernel
def R7_43 : rangeL (kidG (node 9999997 6377292 24) 9999997 (stOf [2, 2, 2, 2]).1 (stOf [2, 2, 2, 2]).2.1 (stOf [2, 2, 2, 2]).2.2) 772 19 = true := by decide +kernel
def L7_44 : band (leaf 9999997 6377292 (stOf [2, 2, 2, 3, 3, 3]).1 3 (stOf [2, 2, 2, 3, 3, 3]).2.2 (stOf [2, 2, 2, 3, 3, 3]).2.1) (Nat.blt 9999997 (Nat.mul (stOf [2, 2, 2, 3, 3, 3]).1 (Nat.mul 216 216))) = true := by decide +kernel
def R7_45 : rangeL (kidG (node 9999997 6377292 24) 9999997 (stOf [2, 2, 2, 3, 3, 3]).1 (stOf [2, 2, 2, 3, 3, 3]).2.1 (stOf [2, 2, 2, 3, 3, 3]).2.2) 2 3 = true := by decide +kernel
def R7_46 : rangeL (kidG (node 9999997 6377292 24) 9999997 (stOf [2, 2, 2, 3, 3, 3]).1 (stOf [2, 2, 2, 3, 3, 3]).2.1 (stOf [2, 2, 2, 3, 3, 3]).2.2) 176 5 = true := by decide +kernel
def R7_47 : rangeL (kidG (node 9999997 6377292 24) 9999997 (stOf [2, 2, 2, 3, 3, 3]).1 (stOf [2, 2, 2, 3, 3, 3]).2.1 (stOf [2, 2, 2, 3, 3, 3]).2.2) 35 181 = true := by decide +kernel
def L7_48 : band (leaf 9999997 6377292 (stOf [2, 2, 2, 3, 3]).1 3 (stOf [2, 2, 2, 3, 3]).2.2 (stOf [2, 2, 2, 3, 3]).2.1) (Nat.blt 9999997 (Nat.mul (stOf [2, 2, 2, 3, 3]).1 (Nat.mul 373 373))) = true := by decide +kernel
def R7_49 : rangeL (kidG (node 9999997 6377292 24) 9999997 (stOf [2, 2, 2, 3, 3]).1 (stOf [2, 2, 2, 3, 3]).2.1 (stOf [2, 2, 2, 3, 3]).2.2) 3 4 = true := by decide +kernel
def R7_50 : rangeL (kidG (node 9999997 6377292 24) 9999997 (stOf [2, 2, 2, 3, 3]).1 (stOf [2, 2, 2, 3, 3]).2.1 (stOf [2, 2, 2, 3, 3]).2.2) 12 7 = true := by decide +kernel
def R7_51 : rangeL (kidG (node 9999997 6377292 24) 9999997 (stOf [2, 2, 2, 3, 3]).1 (stOf [2, 2, 2, 3, 3]).2.1 (stOf [2, 2, 2, 3, 3]).2.2) 354 19 = true := by decide +kernel
def L7_52 : band (leaf 9999997 6377292 (stOf [2, 2, 2, 3, 5]).1 5 (stOf [2, 2, 2, 3, 5]).2.2 (stOf [2, 2, 2, 3, 5]).2.1) (Nat.blt 9999997 (Nat.mul (stOf [2, 2, 2, 3, 5]).1 (Nat.mul 289 289))) = true := by decide +kernel
def R7_53 : rangeL (kidG (node 9999997 6377292 24) 9999997 (stOf [2, 2, 2, 3, 5]).1 (stOf [2, 2, 2, 3, 5]).2.1 (stOf [2, 2, 2, 3, 5]).2.2) 42 5 = true := by decide +kernel
def R7_54 : rangeL (kidG (node 9999997 6377292 24) 9999997 (stOf [2, 2, 2, 3, 5]).1 (stOf [2, 2, 2, 3, 5]).2.1 (stOf [2, 2, 2, 3, 5]).2.2) 242 47 = true := by decide +kernel
def L7_55 : band (leaf 9999997 6377292 (stOf [2, 2, 2, 3]).1 3 (stOf [2, 2, 2, 3]).2.2 (stOf [2, 2, 2, 3]).2.1) (Nat.blt 9999997 (Nat.mul (stOf [2, 2, 2, 3]).1 (Nat.mul 646 646))) = true := by decide +kernel
def R7_56 : rangeL (kidG (node 9999997 6377292 24) 9999997 (stOf [2, 2, 2, 3]).1 (stOf [2, 2, 2, 3]).2.1 (stOf [2, 2, 2, 3]).2.2) 1 4 = true := by decide +kernel
def R7_57 : rangeL (kidG (node 9999997 6377292 24) 9999997 (stOf [2, 2, 2, 3]).1 (stOf [2, 2, 2, 3]).2.1 (stOf [2, 2, 2, 3]).2.2) 5 6 = true := by decide +kernel
def R7_58 : rangeL (kidG (node 9999997 6377292 24) 9999997 (stOf [2, 2, 2, 3]).1 (stOf [2, 2, 2, 3]).2.1 (stOf [2, 2, 2, 3]).2.2) 18 11 = true := by decide +kernel
def R7_59 : rangeL (kidG (node 9999997 6377292 24) 9999997 (stOf [2, 2, 2, 3]).1 (stOf [2, 2, 2, 3]).2.1 (stOf [2, 2, 2, 3]).2.2) 617 29 = true := by decide +kernel
def L7_60 : band (leaf 9999997 6377292 (stOf [2, 2, 2, 5]).1 5 (stOf [2, 2, 2, 5]).2.2 (stOf [2, 2, 2, 5]).2.1) (Nat.blt 9999997 (Nat.mul (stOf [2, 2, 2, 5]).1 (Nat.mul 500 500))) = true := by decide +kernel
def R7_61 : rangeL (kidG (node 9999997 6377292 24) 9999997 (stOf [2, 2, 2, 5]).1 (stOf [2, 2, 2, 5]).2.1 (stOf [2, 2, 2, 5]).2.2) 8 5 = true := by decide +kernel
def R7_62 : rangeL (kidG (node 9999997 6377292 24) 9999997 (stOf [2, 2, 2, 5]).1 (stOf [2, 2, 2, 5]).2.1 (stOf [2, 2, 2, 5]).2.2) 487 13 = true := by decide +kernel
def L7_63 : band (leaf 9999997 6377292 (stOf [2, 2, 2]).1 2 (stOf [2, 2, 2]).2.2 (stOf [2, 2, 2]).2.1) (Nat.blt 9999997 (Nat.mul (stOf [2, 2, 2]).1 (Nat.mul 1119 1119))) = true := by decide +kernel
def R7_64 : rangeL (kidG (node 9999997 6377292 24) 9999997 (stOf [2, 2, 2]).1 (stOf [2, 2, 2]).2.1 (stOf [2, 2, 2]).2.2) 1 4 = true := by decide +kernel
def R7_65 : rangeL (kidG (node 9999997 6377292 24) 9999997 (stOf [2, 2, 2]).1 (stOf [2, 2, 2]).2.1 (stOf [2, 2, 2]).2.2) 5 6 = true := by decide +kernel
def R7_66 : rangeL (kidG (node 9999997 6377292 24) 9999997 (stOf [2, 2, 2]).1 (stOf [2, 2, 2]).2.1 (stOf [2, 2, 2]).2.2) 50 11 = true := by decide +kernel
def R7_67 : rangeL (kidG (node 9999997 6377292 24) 9999997 (stOf [2, 2, 2]).1 (stOf [2, 2, 2]).2.1 (stOf [2, 2, 2]).2.2) 1058 61 = true := by decide +kernel
def L7_68 : band (leaf 9999997 6377292 (stOf [2, 2, 3, 3, 3, 3]).1 3 (stOf [2, 2, 3, 3, 3, 3]).2.2 (stOf [2, 2, 3, 3, 3, 3]).2.1) (Nat.blt 9999997 (Nat.mul (stOf [2, 2, 3, 3, 3, 3]).1 (Nat.mul 176 176))) = true := by decide +kernel
def R7_69 : rangeL (kidG (node 9999997 6377292 24) 9999997 (stOf [2, 2, 3, 3, 3, 3]).1 (stOf [2, 2, 3, 3, 3, 3]).2.1 (stOf [2, 2, 3, 3, 3, 3]).2.2) 14 3 = true := by decide +kernel
def R7_70 : rangeL (kidG (node 9999997 6377292 24) 9999997 (stOf [2, 2, 3, 3, 3, 3]).1 (stOf [2, 2, 3, 3, 3, 3]).2.1 (stOf [2, 2, 3, 3, 3, 3]).2.2) 159 17 = true := by decide +kernel
def L7_71 : band (leaf 9999997 6377292 (stOf [2, 2, 3, 3, 3]).1 3 (stOf [2, 2, 3, 3, 3]).2.2 (stOf [2, 2, 3, 3, 3]).2.1) (Nat.blt 9999997 (Nat.mul (stOf [2, 2, 3, 3, 3]).1 (Nat.mul 305 305))) = true := by decide +kernel
def R7_72 : rangeL (kidG (node 9999997 6377292 24) 9999997 (stOf [2, 2, 3, 3, 3]).1 (stOf [2, 2, 3, 3, 3]).2.1 (stOf [2, 2, 3, 3, 3]).2.2) 13 4 = true := by decide +kernel
def R7_73 : rangeL (kidG (node 9999997 6377292 24) 9999997 (stOf [2, 2, 3, 3, 3]).1 (stOf [2, 2, 3, 3, 3]).2.1 (stOf [2, 2, 3, 3, 3]).2.2) 288 17 = true := by decide +kernel
def L7_74 : band (leaf 9999997 6377292 (stOf [2, 2, 3, 3]).1 3 (stOf [2, 2, 3, 3]).2.2 (stOf [2, 2, 3, 3]).2.1) (Nat.blt 9999997 (Nat.mul (stOf [2, 2, 3, 3]).1 (Nat.mul 528 528))) = true := by decide +kernel
def R7_75 : rangeL (kidG (node 9999997 6377292 24) 9999997 (stOf [2, 2, 3, 3]).1 (stOf [2, 2, 3, 3]).2.1 (stOf [2, 2, 3, 3]).2.2) 3 4 = true := by decide +kernel
def R7_76 : rangeL (kidG (node 9999997 6377292 24) 9999997 (stOf [2, 2, 3, 3]).1 (stOf [2, 2, 3, 3]).2.1 (stOf [2, 2, 3, 3]).2.2) 6 7 = true := by decide +kernel
def R7_77 : rangeL (kidG (node 9999997 6377292 24) 9999997 (stOf [2, 2, 3, 3]).1 (stOf [2, 2, 3, 3]).2.1 (stOf [2, 2, 3, 3]).2.2) 515 13 = true := by decide +kernel
def L7_78 : band (leaf 9999997 6377292 (stOf [2, 2, 3, 5]).1 5 (stOf [2, 2, 3, 5]).2.2 (stOf [2, 2, 3, 5]).2.1) (Nat.blt 9999997 (Nat.mul (stOf [2, 2, 3, 5]).1 (Nat.mul 409 409))) = true := by decide +kernel
def R7_79 : rangeL (kidG (node 9999997 6377292 24) 9999997 (stOf [2, 2, 3, 5]).1 (stOf [2, 2, 3, 5]).2.1 (stOf [2, 2, 3, 5]).2.2) 6 5 = true := by decide +kernel
def R7_80 : rangeL (kidG (node 9999997 6377292 24) 9999997 (stOf [2, 2, 3, 5]).1 (stOf [2, 2, 3, 5]).2.1 (stOf [2, 2, 3, 5]).2.2) 398 11 = true := by decide +kernel
def L7_81 : band (leaf 9999997 6377292 (stOf [2, 2, 3, 7]).1 7 (stOf [2, 2, 3, 7]).2.2 (stOf [2, 2, 3, 7]).2.1) (Nat.blt 9999997 (Nat.mul (stOf [2, 2, 3, 7]).1 (Nat.mul 346 346))) = true := by decide +kernel
def R7_82 : rangeL (kidG (node 9999997 6377292 24) 9999997 (stOf [2, 2, 3, 7]).1 (stOf [2, 2, 3, 7]).2.1 (stOf [2, 2, 3, 7]).2.2) 156 7 = true := by decide +kernel
def R7_83 : rangeL (kidG (node 9999997 6377292 24) 9999997 (stOf [2, 2, 3, 7]).1 (stOf [2, 2, 3, 7]).2.1 (stOf [2, 2, 3, 7]).2.2) 183 163 = true := by decide +kernel
def L7_84 : band (leaf 9999997 6377292 (stOf [2, 2, 3]).1 3 (stOf [2, 2, 3]).2.2 (stOf [2, 2, 3]).2.1) (Nat.blt 9999997 (Nat.mul (stOf [2, 2, 3]).1 (Nat.mul 913 913))) = true := by decide +kernel
def R7_85 : rangeL (kidG (node 9999997 6377292 24) 9999997 (stOf [2, 2, 3]).1 (stOf [2, 2, 3]).2.1 (stOf [2, 2, 3]).2.2) 1 4 = true := by decide +kernel
def R7_86 : rangeL (kidG (node 9999997 6377292 24) 9999997 (stOf [2, 2, 3]).1 (stOf [2, 2, 3]).2.1 (stOf [2, 2, 3]).2.2) 1 6 = true := by decide +kernel
def R7_87 : rangeL (kidG (node 9999997 6377292 24) 9999997 (stOf [2, 2, 3]).1 (stOf [2, 2, 3]).2.1 (stOf [2, 2, 3]).2.2) 9 8 = true := by decide +kernel
def R7_88 : rangeL (kidG (node 9999997 6377292 24) 9999997 (stOf [2, 2, 3]).1 (stOf [2, 2, 3]).2.1 (stOf [2, 2, 3]).2.2) 150 17 = true := by decide +kernel
def R7_89 : rangeL (kidG (node 9999997 6377292 24) 9999997 (stOf [2, 2, 3]).1 (stOf [2, 2, 3]).2.1 (stOf [2, 2, 3]).2.2) 746 167 = true := by decide +kernel
def L7_90 : band (leaf 9999997 6377292 (stOf [2, 2, 5]).1 5 (stOf [2, 2, 5]).2.2 (stOf [2, 2, 5]).2.1) (Nat.blt 9999997 (Nat.mul (stOf [2, 2, 5]).1 (Nat.mul 708 708))) = true := by decide +kernel
def R7_91 : rangeL (kidG (node 9999997 6377292 24) 9999997 (stOf [2, 2, 5]).1 (stOf [2, 2, 5]).2.1 (stOf [2, 2, 5]).2.2) 2 5 = true := by decide +kernel
def R7_92 : rangeL (kidG (node 9999997 6377292 24) 9999997 (stOf [2, 2, 5]).1 (stOf [2, 2, 5]).2.1 (stOf [2, 2, 5]).2.2) 30 7 = true := by decide +kernel
def R7_93 : rangeL (kidG (node 9999997 6377292 24) 9999997 (stOf [2, 2, 5]).1 (stOf [2, 2, 5]).2.1 (stOf [2, 2, 5]).2.2) 671 37 = true := by decide +kernel
def L7_94 : band (leaf 9999997 6377292 (stOf [2, 2]).1 2 (stOf [2, 2]).2.2 (stOf [2, 2]).2.1) (Nat.blt 9999997 (Nat.mul (stOf [2, 2]).1 (Nat.mul 1582 1582))) = true := by decide +kernel
def R7_95 : rangeL (kidG (node 9999997 6377292 24) 9999997 (stOf [2, 2]).1 (stOf [2, 2]).2.1 (stOf [2, 2]).2.2) 1 4 = true := by decide +kernel
def R7_96 : rangeL (kidG (node 9999997 6377292 24) 9999997 (stOf [2, 2]).1 (stOf [2, 2]).2.1 (stOf [2, 2]).2.2) 5 6 = true := by decide +kernel
def R7_97 : rangeL (kidG (node 9999997 6377292 24) 9999997 (stOf [2, 2]).1 (stOf [2, 2]).2.1 (stOf [2, 2]).2.2) 12 11 = true := by decide +kernel
def R7_98 : rangeL (kidG (node 9999997 6377292 24) 9999997 (stOf [2, 2]).1 (stOf [2, 2]).2.1 (stOf [2, 2]).2.2) 1559 23 = true := by decide +kernel
def L7_99 : band (leaf 9999997 6377292 (stOf [2, 3, 3, 3, 3]).1 3 (stOf [2, 3, 3, 3, 3]).2.2 (stOf [2, 3, 3, 3, 3]).2.1) (Nat.blt 9999997 (Nat.mul (stOf [2, 3, 3, 3, 3]).1 (Nat.mul 249 249))) = true := by decide +kernel
def R7_100 : rangeL (kidG (node 9999997 6377292 24) 9999997 (stOf [2, 3, 3, 3, 3]).1 (stOf [2, 3, 3, 3, 3]).2.1 (stOf [2, 3, 3, 3, 3]).2.2) 4 3 = true := by decide +kernel
def R7_101 : rangeL (kidG (node 9999997 6377292 24) 9999997 (stOf [2, 3, 3, 3, 3]).1 (stOf [2, 3, 3, 3, 3]).2.1 (stOf [2, 3, 3, 3, 3]).2.2) 242 7 = true := by decide +kernel
def L7_102 : band (leaf 9999997 6377292 (stOf [2, 3, 3, 3]).1 3 (stOf [2, 3, 3, 3]).2.2 (stOf [2, 3, 3, 3]).2.1) (Nat.blt 9999997 (Nat.mul (stOf [2, 3, 3, 3]).1 (Nat.mul 431 431))) = true := by decide +kernel
def R7_103 : rangeL (kidG (node 9999997 6377292 24) 9999997 (stOf [2, 3, 3, 3]).1 (stOf [2, 3, 3, 3]).2.1 (stOf [2, 3, 3, 3]).2.2) 7 4 = true := by decide +kernel
def R7_104 : rangeL (kidG (node 9999997 6377292 24) 9999997 (stOf [2, 3, 3, 3]).1 (stOf [2, 3, 3, 3]).2.1 (stOf [2, 3, 3, 3]).2.2) 420 11 = true := by decide +kernel
def L7_105 : band (leaf 9999997 6377292 (stOf [2, 3, 3, 5]).1 5 (stOf [2, 3, 3, 5]).2.2 (stOf [2, 3, 3, 5]).2.1) (Nat.blt 9999997 (Nat.mul (stOf [2, 3, 3, 5]).1 (Nat.mul 334 334))) = true := by decide +kernel
def R7_106 : rangeL (kidG (node 9999997 6377292 24) 9999997 (stOf [2, 3, 3, 5]).1 (stOf [2, 3, 3, 5]).2.1 (stOf [2, 3, 3, 5]).2.2) 134 5 = true := by decide +kernel
def R7_107 : rangeL (kidG (node 9999997 6377292 24) 9999997 (stOf [2, 3, 3, 5]).1 (stOf [2, 3, 3, 5]).2.1 (stOf [2, 3, 3, 5]).2.2) 195 139 = true := by decide +kernel
def L7_108 : band (leaf 9999997 6377292 (stOf [2, 3, 3]).1 3 (stOf [2, 3, 3]).2.2 (stOf [2, 3, 3]).2.1) (Nat.blt 9999997 (Nat.mul (stOf [2, 3, 3]).1 (Nat.mul 746 746))) = true := by decide +kernel
def R7_109 : rangeL (kidG (node 9999997 6377292 24) 9999997 (stOf [2, 3, 3]).1 (stOf [2, 3, 3]).2.1 (stOf [2, 3, 3]).2.2) 1 4 = true := by decide +kernel
def R7_110 : rangeL (kidG (node 9999997 6377292 24) 9999997 (stOf [2, 3, 3]).1 (stOf [2, 3, 3]).2.1 (stOf [2, 3, 3]).2.2) 7 6 = true := by decide +kernel
def R7_111 : rangeL (kidG (node 9999997 6377292 24) 9999997 (stOf [2, 3, 3]).1 (stOf [2, 3, 3]).2.1 (stOf [2, 3, 3]).2.2) 696 13 = true := by decide +kernel
def R7_112 : rangeL (kidG (node 9999997 6377292 24) 9999997 (stOf [2, 3, 3]).1 (stOf [2, 3, 3]).2.1 (stOf [2, 3, 3]).2.2) 37 709 = true := by decide +kernel
def L7_113 : band (leaf 9999997 6377292 (stOf [2, 3, 5]).1 5 (stOf [2, 3, 5]).2.2 (stOf [2, 3, 5]).2.1) (Nat.blt 9999997 (Nat.mul (stOf [2, 3, 5]).1 (Nat.mul 578 578))) = true := by decide +kernel
def R7_114 : rangeL (kidG (node 9999997 6377292 24) 9999997 (stOf [2, 3, 5]).1 (stOf [2, 3, 5]).2.1 (stOf [2, 3, 5]).2.2) 2 5 = true := by decide +kernel
def R7_115 : rangeL (kidG (node 9999997 6377292 24) 9999997 (stOf [2, 3, 5]).1 (stOf [2, 3, 5]).2.1 (stOf [2, 3, 5]).2.2) 36 7 = true := by decide +kernel
def R7_116 : rangeL (kidG (node 9999997 6377292 24) 9999997 (stOf [2, 3, 5]).1 (stOf [2, 3, 5]).2.1 (stOf [2, 3, 5]).2.2) 535 43 = true := by decide +kernel
def L7_117 : band (leaf 9999997 6377292 (stOf [2, 3, 7]).1 7 (stOf [2, 3, 7]).2.2 (stOf [2, 3, 7]).2.1) (Nat.blt 9999997 (Nat.mul (stOf [2, 3, 7]).1 (Nat.mul 488 488))) = true := by decide +kernel
def R7_118 : rangeL (kidG (node 9999997 6377292 24) 9999997 (stOf [2, 3, 7]).1 (stOf [2, 3, 7]).2.1 (stOf [2, 3, 7]).2.2) 150 7 = true := by decide +kernel
def R7_119 : rangeL (kidG (node 9999997 6377292 24) 9999997 (stOf [2, 3, 7]).1 (stOf [2, 3, 7]).2.1 (stOf [2, 3, 7]).2.2) 331 157 = true := by decide +kernel
def L7_120 : band (leaf 9999997 6377292 (stOf [2, 3]).1 3 (stOf [2, 3]).2.2 (stOf [2, 3]).2.1) (Nat.blt 9999997 (Nat.mul (stOf [2, 3]).1 (Nat.mul 1291 1291))) = true := by decide +kernel
def R7_121 : rangeL (kidG (node 9999997 6377292 24) 9999997 (stOf [2, 3]).1 (stOf [2, 3]).2.1 (stOf [2, 3]).2.2) 1 4 = true := by decide +kernel
def R7_122 : rangeL (kidG (node 9999997 6377292 24) 9999997 (stOf [2, 3]).1 (stOf [2, 3]).2.1 (stOf [2, 3]).2.2) 1 6 = true := by decide +kernel
def R7_123 : rangeL (kidG (node 9999997 6377292 24) 9999997 (stOf [2, 3]).1 (stOf [2, 3]).2.1 (stOf [2, 3]).2.2) 9 8 = true := by decide +kernel
def R7_124 : rangeL (kidG (node 9999997 6377292 24) 9999997 (stOf [2, 3]).1 (stOf [2, 3]).2.1 (stOf [2, 3]).2.2) 56 17 = true := by decide +kernel
def R7_125 : rangeL (kidG (node 9999997 6377292 24) 9999997 (stOf [2, 3]).1 (stOf [2, 3]).2.1 (stOf [2, 3]).2.2) 1218 73 = true := by decide +kernel
def L7_126 : band (leaf 9999997 6377292 (stOf [2, 5]).1 5 (stOf [2, 5]).2.2 (stOf [2, 5]).2.1) (Nat.blt 9999997 (Nat.mul (stOf [2, 5]).1 (Nat.mul 1000 1000))) = true := by decide +kernel
def R7_127 : rangeL (kidG (node 9999997 6377292 24) 9999997 (stOf [2, 5]).1 (stOf [2, 5]).2.1 (stOf [2, 5]).2.2) 2 5 = true := by decide +kernel
def R7_128 : rangeL (kidG (node 9999997 6377292 24) 9999997 (stOf [2, 5]).1 (stOf [2, 5]).2.1 (stOf [2, 5]).2.2) 10 7 = true := by decide +kernel
def R7_129 : rangeL (kidG (node 9999997 6377292 24) 9999997 (stOf [2, 5]).1 (stOf [2, 5]).2.1 (stOf [2, 5]).2.2) 983 17 = true := by decide +kernel
def L7_130 : band (leaf 9999997 6377292 (stOf [2, 7]).1 7 (stOf [2, 7]).2.2 (stOf [2, 7]).2.1) (Nat.blt 9999997 (Nat.mul (stOf [2, 7]).1 (Nat.mul 846 846))) = true := by decide +kernel
def R7_131 : rangeL (kidG (node 9999997 6377292 24) 9999997 (stOf [2, 7]).1 (stOf [2, 7]).2.1 (stOf [2, 7]).2.2) 16 7 = true := by decide +kernel
def R7_132 : rangeL (kidG (node 9999997 6377292 24) 9999997 (stOf [2, 7]).1 (stOf [2, 7]).2.1 (stOf [2, 7]).2.2) 823 23 = true := by decide +kernel
def L7_133 : band (leaf 9999997 6377292 (stOf [2]).1 2 (stOf [2]).2.2 (stOf [2]).2.1) (Nat.blt 9999997 (Nat.mul (stOf [2]).1 (Nat.mul 2237 2237))) = true := by decide +kernel
def R7_134 : rangeL (kidG (node 9999997 6377292 24) 9999997 (stOf [2]).1 (stOf [2]).2.1 (stOf [2]).2.2) 1 4 = true := by decide +kernel
def R7_135 : rangeL (kidG (node 9999997 6377292 24) 9999997 (stOf [2]).1 (stOf [2]).2.1 (stOf [2]).2.2) 1 6 = true := by decide +kernel
def R7_136 : rangeL (kidG (node 9999997 6377292 24) 9999997 (stOf [2]).1 (stOf [2]).2.1 (stOf [2]).2.2) 9 8 = true := by decide +kernel
def R7_137 : rangeL (kidG (node 9999997 6377292 24) 9999997 (stOf [2]).1 (stOf [2]).2.1 (stOf [2]).2.2) 2220 17 = true := by decide +kernel
def L7_138 : band (leaf 9999997 6377292 (stOf [3, 3, 3, 3]).1 3 (stOf [3, 3, 3, 3]).2.2 (stOf [3, 3, 3, 3]).2.1) (Nat.blt 9999997 (Nat.mul (stOf [3, 3, 3, 3]).1 (Nat.mul 352 352))) = true := by decide +kernel
def R7_139 : rangeL (kidG (node 9999997 6377292 24) 9999997 (stOf [3, 3, 3, 3]).1 (stOf [3, 3, 3, 3]).2.1 (stOf [3, 3, 3, 3]).2.2) 28 3 = true := by decide +kernel
def R7_140 : rangeL (kidG (node 9999997 6377292 24) 9999997 (stOf [3, 3, 3, 3]).1 (stOf [3, 3, 3, 3]).2.1 (stOf [3, 3, 3, 3]).2.2) 321 31 = true := by decide +kernel
def L7_141 : band (leaf 9999997 6377292 (stOf [3, 3, 3]).1 3 (stOf [3, 3, 3]).2.2 (stOf [3, 3, 3]).2.1) (Nat.blt 9999997 (Nat.mul (stOf [3, 3, 3]).1 (Nat.mul 609 609))) = true := by decide +kernel
def R7_142 : rangeL (kidG (node 9999997 6377292 24) 9999997 (stOf [3, 3, 3]).1 (stOf [3, 3, 3]).2.1 (stOf [3, 3, 3]).2.2) 19 4 = true := by decide +kernel
def R7_143 : rangeL (kidG (node 9999997 6377292 24) 9999997 (stOf [3, 3, 3]).1 (stOf [3, 3, 3]).2.1 (stOf [3, 3, 3]).2.2) 586 23 = true := by decide +kernel
def L7_144 : band (leaf 9999997 6377292 (stOf [3, 3, 5]).1 5 (stOf [3, 3, 5]).2.2 (stOf [3, 3, 5]).2.1) (Nat.blt 9999997 (Nat.mul (stOf [3, 3, 5]).1 (Nat.mul 472 472))) = true := by decide +kernel
def R7_145 : rangeL (kidG (node 9999997 6377292 24) 9999997 (stOf [3, 3, 5]).1 (stOf [3, 3, 5]).2.1 (stOf [3, 3, 5]).2.2) 344 5 = true := by decide +kernel
def R7_146 : rangeL (kidG (node 9999997 6377292 24) 9999997 (stOf [3, 3, 5]).1 (stOf [3, 3, 5]).2.1 (stOf [3, 3, 5]).2.2) 123 349 = true := by decide +kernel
def L7_147 : band (leaf 9999997 6377292 (stOf [3, 3]).1 3 (stOf [3, 3]).2.2 (stOf [3, 3]).2.1) (Nat.blt 9999997 (Nat.mul (stOf [3, 3]).1 (Nat.mul 1055 1055))) = true := by decide +kernel
def R7_148 : rangeL (kidG (node 9999997 6377292 24) 9999997 (stOf [3, 3]).1 (stOf [3, 3]).2.1 (stOf [3, 3]).2.2) 1 4 = true := by decide +kernel
def R7_149 : rangeL (kidG (node 9999997 6377292 24) 9999997 (stOf [3, 3]).1 (stOf [3, 3]).2.1 (stOf [3, 3]).2.2) 55 6 = true := by decide +kernel
def R7_150 : rangeL (kidG (node 9999997 6377292 24) 9999997 (stOf [3, 3]).1 (stOf [3, 3]).2.1 (stOf [3, 3]).2.2) 994 61 = true := by decide +kernel
def L7_151 : band (leaf 9999997 6377292 (stOf [3, 5]).1 5 (stOf [3, 5]).2.2 (stOf [3, 5]).2.1) (Nat.blt 9999997 (Nat.mul (stOf [3, 5]).1 (Nat.mul 817 817))) = true := by decide +kernel
def R7_152 : rangeL (kidG (node 9999997 6377292 24) 9999997 (stOf [3, 5]).1 (stOf [3, 5]).2.1 (stOf [3, 5]).2.2) 6 5 = true := by decide +kernel
def R7_153 : rangeL (kidG (node 9999997 6377292 24) 9999997 (stOf [3, 5]).1 (stOf [3, 5]).2.1 (stOf [3, 5]).2.2) 806 11 = true := by decide +kernel
def L7_154 : band (leaf 9999997 6377292 (stOf [3]).1 3 (stOf [3]).2.2 (stOf [3]).2.1) (Nat.blt 9999997 (Nat.mul (stOf [3]).1 (Nat.mul 1826 1826))) = true := by decide +kernel
def R7_155 : rangeL (kidG (node 9999997 6377292 24) 9999997 (stOf [3]).1 (stOf [3]).2.1 (stOf [3]).2.2) 1 4 = true := by decide +kernel
def R7_156 : rangeL (kidG (node 9999997 6377292 24) 9999997 (stOf [3]).1 (stOf [3]).2.1 (stOf [3]).2.2) 11 6 = true := by decide +kernel
def R7_157 : rangeL (kidG (node 9999997 6377292 24) 9999997 (stOf [3]).1 (stOf [3]).2.1 (stOf [3]).2.2) 1809 17 = true := by decide +kernel
def L7_158 : band (leaf 9999997 6377292 (stOf [5]).1 5 (stOf [5]).2.2 (stOf [5]).2.1) (Nat.blt 9999997 (Nat.mul (stOf [5]).1 (Nat.mul 1415 1415))) = true := by decide +kernel
def R7_159 : rangeL (kidG (node 9999997 6377292 24) 9999997 (stOf [5]).1 (stOf [5]).2.1 (stOf [5]).2.2) 8 5 = true := by decide +kernel
def R7_160 : rangeL (kidG (node 9999997 6377292 24) 9999997 (stOf [5]).1 (stOf [5]).2.1 (stOf [5]).2.2) 1402 13 = true := by decide +kernel
def L7_161 : band (leaf 9999997 6377292 (stOf []).1 2 (stOf []).2.2 (stOf []).2.1) (Nat.blt 9999997 (Nat.mul (stOf []).1 (Nat.mul 3163 3163))) = true := by decide +kernel
def R7_162 : rangeL (kidG (node 9999997 6377292 24) 9999997 (stOf []).1 (stOf []).2.1 (stOf []).2.2) 1 4 = true := by decide +kernel
def R7_163 : rangeL (kidG (node 9999997 6377292 24) 9999997 (stOf []).1 (stOf []).2.1 (stOf []).2.2) 11 6 = true := by decide +kernel
def R7_164 : rangeL (kidG (node 9999997 6377292 24) 9999997 (stOf []).1 (stOf []).2.1 (stOf []).2.2) 3146 17 = true := by decide +kernel

theorem C5_0 (hI : InvS (stOf [2, 2])) : Cov 99997 78732 (stOf [2, 2]).1 2 :=
  cov_split 99997 78732 2 159 (stOf [2, 2]) (by norm_num) hI L5_0
    (KR_trans 99997 78732 _ _ _ _ (KR_range 99997 78732 (stOf [2, 2]) 3 2 5 (by norm_num) (by norm_num) R5_1 hI)
    (KR_range 99997 78732 (stOf [2, 2]) 154 5 159 (by norm_num) (by norm_num) R5_2 hI))
theorem C5_1 (hI : InvS (stOf [2])) : Cov 99997 78732 (stOf [2]).1 2 :=
  cov_split 99997 78732 2 224 (stOf [2]) (by norm_num) hI L5_3
    (KR_trans 99997 78732 _ _ _ _ (KR_heavy 99997 78732 [2] 2 3 (by norm_num) (by norm_num) C5_0 hI)
    (KR_range 99997 78732 (stOf [2]) 221 3 224 (by norm_num) (by norm_num) R5_4 hI))
theorem C5_2 (hI : InvS (stOf [])) : Cov 99997 78732 (stOf []).1 2 :=
  cov_split 99997 78732 2 317 (stOf []) (by norm_num) hI L5_5
    (KR_trans 99997 78732 _ _ _ _ (KR_heavy 99997 78732 [] 2 3 (by norm_num) (by norm_num) C5_1 hI)
    (KR_range 99997 78732 (stOf []) 314 3 317 (by norm_num) (by norm_num) R5_6 hI))
theorem hT5 : 78732 ≤ dps (10 ^ 5 - 2) := le_trans (by norm_num) (Digit93811.two_main 4)
theorem C6_0 (hI : InvS (stOf [2, 2, 2, 2, 2, 2])) : Cov 999997 708588 (stOf [2, 2, 2, 2, 2, 2]).1 2 :=
  cov_split 999997 708588 2 125 (stOf [2, 2, 2, 2, 2, 2]) (by norm_num) hI L6_0
    (KR_trans 999997 708588 _ _ _ _ (KR_range 999997 708588 (stOf [2, 2, 2, 2, 2, 2]) 1 2 3 (by norm_num) (by norm_num) R6_1 hI)
    (KR_range 999997 708588 (stOf [2, 2, 2, 2, 2, 2]) 122 3 125 (by norm_num) (by norm_num) R6_2 hI))
theorem C6_1 (hI : InvS (stOf [2, 2, 2, 2, 2])) : Cov 999997 708588 (stOf [2, 2, 2, 2, 2]).1 2 :=
  cov_split 999997 708588 2 177 (stOf [2, 2, 2, 2, 2]) (by norm_num) hI L6_3
    (KR_trans 999997 708588 _ _ _ _ (KR_heavy 999997 708588 [2, 2, 2, 2, 2] 2 3 (by norm_num) (by norm_num) C6_0 hI)
    (KR_range 999997 708588 (stOf [2, 2, 2, 2, 2]) 174 3 177 (by norm_num) (by norm_num) R6_4 hI))
theorem C6_2 (hI : InvS (stOf [2, 2, 2, 2])) : Cov 999997 708588 (stOf [2, 2, 2, 2]).1 2 :=
  cov_split 999997 708588 2 250 (stOf [2, 2, 2, 2]) (by norm_num) hI L6_5
    (KR_trans 999997 708588 _ _ _ _ (KR_heavy 999997 708588 [2, 2, 2, 2] 2 3 (by norm_num) (by norm_num) C6_1 hI)
    (KR_trans 999997 708588 _ _ _ _ (KR_range 999997 708588 (stOf [2, 2, 2, 2]) 4 3 7 (by norm_num) (by norm_num) R6_6 hI)
    (KR_range 999997 708588 (stOf [2, 2, 2, 2]) 243 7 250 (by norm_num) (by norm_num) R6_7 hI)))
theorem C6_3 (hI : InvS (stOf [2, 2, 2, 3])) : Cov 999997 708588 (stOf [2, 2, 2, 3]).1 3 :=
  cov_split 999997 708588 3 205 (stOf [2, 2, 2, 3]) (by norm_num) hI L6_8
    (KR_trans 999997 708588 _ _ _ _ (KR_range 999997 708588 (stOf [2, 2, 2, 3]) 16 3 19 (by norm_num) (by norm_num) R6_9 hI)
    (KR_range 999997 708588 (stOf [2, 2, 2, 3]) 186 19 205 (by norm_num) (by norm_num) R6_10 hI))
theorem C6_4 (hI : InvS (stOf [2, 2, 2])) : Cov 999997 708588 (stOf [2, 2, 2]).1 2 :=
  cov_split 999997 708588 2 354 (stOf [2, 2, 2]) (by norm_num) hI L6_11
    (KR_trans 999997 708588 _ _ _ _ (KR_heavy 999997 708588 [2, 2, 2] 2 3 (by norm_num) (by norm_num) C6_2 hI)
    (KR_trans 999997 708588 _ _ _ _ (KR_heavy 999997 708588 [2, 2, 2] 3 4 (by norm_num) (by norm_num) C6_3 hI)
    (KR_range 999997 708588 (stOf [2, 2, 2]) 350 4 354 (by norm_num) (by norm_num) R6_12 hI)))
theorem C6_5 (hI : InvS (stOf [2, 2, 3])) : Cov 999997 708588 (stOf [2, 2, 3]).1 3 :=
  cov_split 999997 708588 3 289 (stOf [2, 2, 3]) (by norm_num) hI L6_13
    (KR_trans 999997 708588 _ _ _ _ (KR_range 999997 708588 (stOf [2, 2, 3]) 2 3 5 (by norm_num) (by norm_num) R6_14 hI)
    (KR_range 999997 708588 (stOf [2, 2, 3]) 284 5 289 (by norm_num) (by norm_num) R6_15 hI))
theorem C6_6 (hI : InvS (stOf [2, 2])) : Cov 999997 708588 (stOf [2, 2]).1 2 :=
  cov_split 999997 708588 2 500 (stOf [2, 2]) (by norm_num) hI L6_16
    (KR_trans 999997 708588 _ _ _ _ (KR_heavy 999997 708588 [2, 2] 2 3 (by norm_num) (by norm_num) C6_4 hI)
    (KR_trans 999997 708588 _ _ _ _ (KR_heavy 999997 708588 [2, 2] 3 4 (by norm_num) (by norm_num) C6_5 hI)
    (KR_range 999997 708588 (stOf [2, 2]) 496 4 500 (by norm_num) (by norm_num) R6_17 hI)))
theorem C6_7 (hI : InvS (stOf [2, 3])) : Cov 999997 708588 (stOf [2, 3]).1 3 :=
  cov_split 999997 708588 3 409 (stOf [2, 3]) (by norm_num) hI L6_18
    (KR_trans 999997 708588 _ _ _ _ (KR_range 999997 708588 (stOf [2, 3]) 2 3 5 (by norm_num) (by norm_num) R6_19 hI)
    (KR_range 999997 708588 (stOf [2, 3]) 404 5 409 (by norm_num) (by norm_num) R6_20 hI))
theorem C6_8 (hI : InvS (stOf [2])) : Cov 999997 708588 (stOf [2]).1 2 :=
  cov_split 999997 708588 2 708 (stOf [2]) (by norm_num) hI L6_21
    (KR_trans 999997 708588 _ _ _ _ (KR_heavy 999997 708588 [2] 2 3 (by norm_num) (by norm_num) C6_6 hI)
    (KR_trans 999997 708588 _ _ _ _ (KR_heavy 999997 708588 [2] 3 4 (by norm_num) (by norm_num) C6_7 hI)
    (KR_range 999997 708588 (stOf [2]) 704 4 708 (by norm_num) (by norm_num) R6_22 hI)))
theorem C6_9 (hI : InvS (stOf [3])) : Cov 999997 708588 (stOf [3]).1 3 :=
  cov_split 999997 708588 3 578 (stOf [3]) (by norm_num) hI L6_23
    (KR_trans 999997 708588 _ _ _ _ (KR_range 999997 708588 (stOf [3]) 4 3 7 (by norm_num) (by norm_num) R6_24 hI)
    (KR_range 999997 708588 (stOf [3]) 571 7 578 (by norm_num) (by norm_num) R6_25 hI))
theorem C6_10 (hI : InvS (stOf [])) : Cov 999997 708588 (stOf []).1 2 :=
  cov_split 999997 708588 2 1000 (stOf []) (by norm_num) hI L6_26
    (KR_trans 999997 708588 _ _ _ _ (KR_heavy 999997 708588 [] 2 3 (by norm_num) (by norm_num) C6_8 hI)
    (KR_trans 999997 708588 _ _ _ _ (KR_heavy 999997 708588 [] 3 4 (by norm_num) (by norm_num) C6_9 hI)
    (KR_range 999997 708588 (stOf []) 996 4 1000 (by norm_num) (by norm_num) R6_27 hI)))
theorem hT6 : 708588 ≤ dps (10 ^ 6 - 2) := le_trans (by norm_num) (Digit93811.two_main 5)
theorem C7_0 (hI : InvS (stOf [2, 2, 2, 2, 2, 2, 2, 2, 2, 2])) : Cov 9999997 6377292 (stOf [2, 2, 2, 2, 2, 2, 2, 2, 2, 2]).1 2 :=
  cov_split 9999997 6377292 2 99 (stOf [2, 2, 2, 2, 2, 2, 2, 2, 2, 2]) (by norm_num) hI L7_0
    (KR_trans 9999997 6377292 _ _ _ _ (KR_range 9999997 6377292 (stOf [2, 2, 2, 2, 2, 2, 2, 2, 2, 2]) 5 2 7 (by norm_num) (by norm_num) R7_1 hI)
    (KR_range 9999997 6377292 (stOf [2, 2, 2, 2, 2, 2, 2, 2, 2, 2]) 92 7 99 (by norm_num) (by norm_num) R7_2 hI))
theorem C7_1 (hI : InvS (stOf [2, 2, 2, 2, 2, 2, 2, 2, 2])) : Cov 9999997 6377292 (stOf [2, 2, 2, 2, 2, 2, 2, 2, 2]).1 2 :=
  cov_split 9999997 6377292 2 140 (stOf [2, 2, 2, 2, 2, 2, 2, 2, 2]) (by norm_num) hI L7_3
    (KR_trans 9999997 6377292 _ _ _ _ (KR_heavy 9999997 6377292 [2, 2, 2, 2, 2, 2, 2, 2, 2] 2 3 (by norm_num) (by norm_num) C7_0 hI)
    (KR_range 9999997 6377292 (stOf [2, 2, 2, 2, 2, 2, 2, 2, 2]) 137 3 140 (by norm_num) (by norm_num) R7_4 hI))
theorem C7_2 (hI : InvS (stOf [2, 2, 2, 2, 2, 2, 2, 2])) : Cov 9999997 6377292 (stOf [2, 2, 2, 2, 2, 2, 2, 2]).1 2 :=
  cov_split 9999997 6377292 2 198 (stOf [2, 2, 2, 2, 2, 2, 2, 2]) (by norm_num) hI L7_5
    (KR_trans 9999997 6377292 _ _ _ _ (KR_heavy 9999997 6377292 [2, 2, 2, 2, 2, 2, 2, 2] 2 3 (by norm_num) (by norm_num) C7_1 hI)
    (KR_trans 9999997 6377292 _ _ _ _ (KR_range 9999997 6377292 (stOf [2, 2, 2, 2, 2, 2, 2, 2]) 4 3 7 (by norm_num) (by norm_num) R7_6 hI)
    (KR_range 9999997 6377292 (stOf [2, 2, 2, 2, 2, 2, 2, 2]) 191 7 198 (by norm_num) (by norm_num) R7_7 hI)))
theorem C7_3 (hI : InvS (stOf [2, 2, 2, 2, 2, 2, 2, 3])) : Cov 9999997 6377292 (stOf [2, 2, 2, 2, 2, 2, 2, 3]).1 3 :=
  cov_split 9999997 6377292 3 162 (stOf [2, 2, 2, 2, 2, 2, 2, 3]) (by norm_num) hI L7_8
    (KR_trans 9999997 6377292 _ _ _ _ (KR_range 9999997 6377292 (stOf [2, 2, 2, 2, 2, 2, 2, 3]) 4 3 7 (by norm_num) (by norm_num) R7_9 hI)
    (KR_range 9999997 6377292 (stOf [2, 2, 2, 2, 2, 2, 2, 3]) 155 7 162 (by norm_num) (by norm_num) R7_10 hI))
theorem C7_4 (hI : InvS (stOf [2, 2, 2, 2, 2, 2, 2])) : Cov 9999997 6377292 (stOf [2, 2, 2, 2, 2, 2, 2]).1 2 :=
  cov_split 9999997 6377292 2 280 (stOf [2, 2, 2, 2, 2, 2, 2]) (by norm_num) hI L7_11
    (KR_trans 9999997 6377292 _ _ _ _ (KR_heavy 9999997 6377292 [2, 2, 2, 2, 2, 2, 2] 2 3 (by norm_num) (by norm_num) C7_2 hI)
    (KR_trans 9999997 6377292 _ _ _ _ (KR_heavy 9999997 6377292 [2, 2, 2, 2, 2, 2, 2] 3 4 (by norm_num) (by norm_num) C7_3 hI)
    (KR_range 9999997 6377292 (stOf [2, 2, 2, 2, 2, 2, 2]) 276 4 280 (by norm_num) (by norm_num) R7_12 hI)))
theorem C7_5 (hI : InvS (stOf [2, 2, 2, 2, 2, 2, 3, 3])) : Cov 9999997 6377292 (stOf [2, 2, 2, 2, 2, 2, 3, 3]).1 3 :=
  cov_split 9999997 6377292 3 132 (stOf [2, 2, 2, 2, 2, 2, 3, 3]) (by norm_num) hI L7_13
    (KR_trans 9999997 6377292 _ _ _ _ (KR_range 9999997 6377292 (stOf [2, 2, 2, 2, 2, 2, 3, 3]) 50 3 53 (by norm_num) (by norm_num) R7_14 hI)
    (KR_range 9999997 6377292 (stOf [2, 2, 2, 2, 2, 2, 3, 3]) 79 53 132 (by norm_num) (by norm_num) R7_15 hI))
theorem C7_6 (hI : InvS (stOf [2, 2, 2, 2, 2, 2, 3])) : Cov 9999997 6377292 (stOf [2, 2, 2, 2, 2, 2, 3]).1 3 :=
  cov_split 9999997 6377292 3 229 (stOf [2, 2, 2, 2, 2, 2, 3]) (by norm_num) hI L7_16
    (KR_trans 9999997 6377292 _ _ _ _ (KR_heavy 9999997 6377292 [2, 2, 2, 2, 2, 2, 3] 3 4 (by norm_num) (by norm_num) C7_5 hI)
    (KR_range 9999997 6377292 (stOf [2, 2, 2, 2, 2, 2, 3]) 225 4 229 (by norm_num) (by norm_num) R7_17 hI))
theorem C7_7 (hI : InvS (stOf [2, 2, 2, 2, 2, 2])) : Cov 9999997 6377292 (stOf [2, 2, 2, 2, 2, 2]).1 2 :=
  cov_split 9999997 6377292 2 396 (stOf [2, 2, 2, 2, 2, 2]) (by norm_num) hI L7_18
    (KR_trans 9999997 6377292 _ _ _ _ (KR_heavy 9999997 6377292 [2, 2, 2, 2, 2, 2] 2 3 (by norm_num) (by norm_num) C7_4 hI)
    (KR_trans 9999997 6377292 _ _ _ _ (KR_heavy 9999997 6377292 [2, 2, 2, 2, 2, 2] 3 4 (by norm_num) (by norm_num) C7_6 hI)
    (KR_trans 9999997 6377292 _ _ _ _ (KR_range 9999997 6377292 (stOf [2, 2, 2, 2, 2, 2]) 235 4 239 (by norm_num) (by norm_num) R7_19 hI)
    (KR_range 9999997 6377292 (stOf [2, 2, 2, 2, 2, 2]) 157 239 396 (by norm_num) (by norm_num) R7_20 hI))))
theorem C7_8 (hI : InvS (stOf [2, 2, 2, 2, 2, 3, 3])) : Cov 9999997 6377292 (stOf [2, 2, 2, 2, 2, 3, 3]).1 3 :=
  cov_split 9999997 6377292 3 187 (stOf [2, 2, 2, 2, 2, 3, 3]) (by norm_num) hI L7_21
    (KR_trans 9999997 6377292 _ _ _ _ (KR_range 9999997 6377292 (stOf [2, 2, 2, 2, 2, 3, 3]) 2 3 5 (by norm_num) (by norm_num) R7_22 hI)
    (KR_range 9999997 6377292 (stOf [2, 2, 2, 2, 2, 3, 3]) 182 5 187 (by norm_num) (by norm_num) R7_23 hI))
theorem C7_9 (hI : InvS (stOf [2, 2, 2, 2, 2, 3])) : Cov 9999997 6377292 (stOf [2, 2, 2, 2, 2, 3]).1 3 :=
  cov_split 9999997 6377292 3 323 (stOf [2, 2, 2, 2, 2, 3]) (by norm_num) hI L7_24
    (KR_trans 9999997 6377292 _ _ _ _ (KR_heavy 9999997 6377292 [2, 2, 2, 2, 2, 3] 3 4 (by norm_num) (by norm_num) C7_8 hI)
    (KR_trans 9999997 6377292 _ _ _ _ (KR_range 9999997 6377292 (stOf [2, 2, 2, 2, 2, 3]) 7 4 11 (by norm_num) (by norm_num) R7_25 hI)
    (KR_range 9999997 6377292 (stOf [2, 2, 2, 2, 2, 3]) 312 11 323 (by norm_num) (by norm_num) R7_26 hI)))
theorem C7_10 (hI : InvS (stOf [2, 2, 2, 2, 2])) : Cov 9999997 6377292 (stOf [2, 2, 2, 2, 2]).1 2 :=
  cov_split 9999997 6377292 2 560 (stOf [2, 2, 2, 2, 2]) (by norm_num) hI L7_27
    (KR_trans 9999997 6377292 _ _ _ _ (KR_heavy 9999997 6377292 [2, 2, 2, 2, 2] 2 3 (by norm_num) (by norm_num) C7_7 hI)
    (KR_trans 9999997 6377292 _ _ _ _ (KR_heavy 9999997 6377292 [2, 2, 2, 2, 2] 3 4 (by norm_num) (by norm_num) C7_9 hI)
    (KR_trans 9999997 6377292 _ _ _ _ (KR_range 9999997 6377292 (stOf [2, 2, 2, 2, 2]) 7 4 11 (by norm_num) (by norm_num) R7_28 hI)
    (KR_range 9999997 6377292 (stOf [2, 2, 2, 2, 2]) 549 11 560 (by norm_num) (by norm_num) R7_29 hI))))
theorem C7_11 (hI : InvS (stOf [2, 2, 2, 2, 3, 3, 3])) : Cov 9999997 6377292 (stOf [2, 2, 2, 2, 3, 3, 3]).1 3 :=
  cov_split 9999997 6377292 3 153 (stOf [2, 2, 2, 2, 3, 3, 3]) (by norm_num) hI L7_30
    (KR_trans 9999997 6377292 _ _ _ _ (KR_range 9999997 6377292 (stOf [2, 2, 2, 2, 3, 3, 3]) 8 3 11 (by norm_num) (by norm_num) R7_31 hI)
    (KR_range 9999997 6377292 (stOf [2, 2, 2, 2, 3, 3, 3]) 142 11 153 (by norm_num) (by norm_num) R7_32 hI))
theorem C7_12 (hI : InvS (stOf [2, 2, 2, 2, 3, 3])) : Cov 9999997 6377292 (stOf [2, 2, 2, 2, 3, 3]).1 3 :=
  cov_split 9999997 6377292 3 264 (stOf [2, 2, 2, 2, 3, 3]) (by norm_num) hI L7_33
    (KR_trans 9999997 6377292 _ _ _ _ (KR_heavy 9999997 6377292 [2, 2, 2, 2, 3, 3] 3 4 (by norm_num) (by norm_num) C7_11 hI)
    (KR_trans 9999997 6377292 _ _ _ _ (KR_range 9999997 6377292 (stOf [2, 2, 2, 2, 3, 3]) 9 4 13 (by norm_num) (by norm_num) R7_34 hI)
    (KR_range 9999997 6377292 (stOf [2, 2, 2, 2, 3, 3]) 251 13 264 (by norm_num) (by norm_num) R7_35 hI)))
theorem C7_13 (hI : InvS (stOf [2, 2, 2, 2, 3])) : Cov 9999997 6377292 (stOf [2, 2, 2, 2, 3]).1 3 :=
  cov_split 9999997 6377292 3 457 (stOf [2, 2, 2, 2, 3]) (by norm_num) hI L7_36
    (KR_trans 9999997 6377292 _ _ _ _ (KR_heavy 9999997 6377292 [2, 2, 2, 2, 3] 3 4 (by norm_num) (by norm_num) C7_12 hI)
    (KR_trans 9999997 6377292 _ _ _ _ (KR_range 9999997 6377292 (stOf [2, 2, 2, 2, 3]) 3 4 7 (by norm_num) (by norm_num) R7_37 hI)
    (KR_trans 9999997 6377292 _ _ _ _ (KR_range 9999997 6377292 (stOf [2, 2, 2, 2, 3]) 10 7 17 (by norm_num) (by norm_num) R7_38 hI)
    (KR_range 9999997 6377292 (stOf [2, 2, 2, 2, 3]) 440 17 457 (by norm_num) (by norm_num) R7_39 hI))))
theorem C7_14 (hI : InvS (stOf [2, 2, 2, 2])) : Cov 9999997 6377292 (stOf [2, 2, 2, 2]).1 2 :=
  cov_split 9999997 6377292 2 791 (stOf [2, 2, 2, 2]) (by norm_num) hI L7_40
    (KR_trans 9999997 6377292 _ _ _ _ (KR_heavy 9999997 6377292 [2, 2, 2, 2] 2 3 (by norm_num) (by norm_num) C7_10 hI)
    (KR_trans 9999997 6377292 _ _ _ _ (KR_heavy 9999997 6377292 [2, 2, 2, 2] 3 4 (by norm_num) (by norm_num) C7_13 hI)
    (KR_trans 9999997 6377292 _ _ _ _ (KR_range 9999997 6377292 (stOf [2, 2, 2, 2]) 3 4 7 (by norm_num) (by norm_num) R7_41 hI)
    (KR_trans 9999997 6377292 _ _ _ _ (KR_range 9999997 6377292 (stOf [2, 2, 2, 2]) 12 7 19 (by norm_num) (by norm_num) R7_42 hI)
    (KR_range 9999997 6377292 (stOf [2, 2, 2, 2]) 772 19 791 (by norm_num) (by norm_num) R7_43 hI)))))
theorem C7_15 (hI : InvS (stOf [2, 2, 2, 3, 3, 3])) : Cov 9999997 6377292 (stOf [2, 2, 2, 3, 3, 3]).1 3 :=
  cov_split 9999997 6377292 3 216 (stOf [2, 2, 2, 3, 3, 3]) (by norm_num) hI L7_44
    (KR_trans 9999997 6377292 _ _ _ _ (KR_range 9999997 6377292 (stOf [2, 2, 2, 3, 3, 3]) 2 3 5 (by norm_num) (by norm_num) R7_45 hI)
    (KR_trans 9999997 6377292 _ _ _ _ (KR_range 9999997 6377292 (stOf [2, 2, 2, 3, 3, 3]) 176 5 181 (by norm_num) (by norm_num) R7_46 hI)
    (KR_range 9999997 6377292 (stOf [2, 2, 2, 3, 3, 3]) 35 181 216 (by norm_num) (by norm_num) R7_47 hI)))
theorem C7_16 (hI : InvS (stOf [2, 2, 2, 3, 3])) : Cov 9999997 6377292 (stOf [2, 2, 2, 3, 3]).1 3 :=
  cov_split 9999997 6377292 3 373 (stOf [2, 2, 2, 3, 3]) (by norm_num) hI L7_48
    (KR_trans 9999997 6377292 _ _ _ _ (KR_heavy 9999997 6377292 [2, 2, 2, 3, 3] 3 4 (by norm_num) (by norm_num) C7_15 hI)
    (KR_trans 9999997 6377292 _ _ _ _ (KR_range 9999997 6377292 (stOf [2, 2, 2, 3, 3]) 3 4 7 (by norm_num) (by norm_num) R7_49 hI)
    (KR_trans 9999997 6377292 _ _ _ _ (KR_range 9999997 6377292 (stOf [2, 2, 2, 3, 3]) 12 7 19 (by norm_num) (by norm_num) R7_50 hI)
    (KR_range 9999997 6377292 (stOf [2, 2, 2, 3, 3]) 354 19 373 (by norm_num) (by norm_num) R7_51 hI))))
theorem C7_17 (hI : InvS (stOf [2, 2, 2, 3, 5])) : Cov 9999997 6377292 (stOf [2, 2, 2, 3, 5]).1 5 :=
  cov_split 9999997 6377292 5 289 (stOf [2, 2, 2, 3, 5]) (by norm_num) hI L7_52
    (KR_trans 9999997 6377292 _ _ _ _ (KR_range 9999997 6377292 (stOf [2, 2, 2, 3, 5]) 42 5 47 (by norm_num) (by norm_num) R7_53 hI)
    (KR_range 9999997 6377292 (stOf [2, 2, 2, 3, 5]) 242 47 289 (by norm_num) (by norm_num) R7_54 hI))
theorem C7_18 (hI : InvS (stOf [2, 2, 2, 3])) : Cov 9999997 6377292 (stOf [2, 2, 2, 3]).1 3 :=
  cov_split 9999997 6377292 3 646 (stOf [2, 2, 2, 3]) (by norm_num) hI L7_55
    (KR_trans 9999997 6377292 _ _ _ _ (KR_heavy 9999997 6377292 [2, 2, 2, 3] 3 4 (by norm_num) (by norm_num) C7_16 hI)
    (KR_trans 9999997 6377292 _ _ _ _ (KR_range 9999997 6377292 (stOf [2, 2, 2, 3]) 1 4 5 (by norm_num) (by norm_num) R7_56 hI)
    (KR_trans 9999997 6377292 _ _ _ _ (KR_heavy 9999997 6377292 [2, 2, 2, 3] 5 6 (by norm_num) (by norm_num) C7_17 hI)
    (KR_trans 9999997 6377292 _ _ _ _ (KR_range 9999997 6377292 (stOf [2, 2, 2, 3]) 5 6 11 (by norm_num) (by norm_num) R7_57 hI)
    (KR_trans 9999997 6377292 _ _ _ _ (KR_range 9999997 6377292 (stOf [2, 2, 2, 3]) 18 11 29 (by norm_num) (by norm_num) R7_58 hI)
    (KR_range 9999997 6377292 (stOf [2, 2, 2, 3]) 617 29 646 (by norm_num) (by norm_num) R7_59 hI))))))
theorem C7_19 (hI : InvS (stOf [2, 2, 2, 5])) : Cov 9999997 6377292 (stOf [2, 2, 2, 5]).1 5 :=
  cov_split 9999997 6377292 5 500 (stOf [2, 2, 2, 5]) (by norm_num) hI L7_60
    (KR_trans 9999997 6377292 _ _ _ _ (KR_range 9999997 6377292 (stOf [2, 2, 2, 5]) 8 5 13 (by norm_num) (by norm_num) R7_61 hI)
    (KR_range 9999997 6377292 (stOf [2, 2, 2, 5]) 487 13 500 (by norm_num) (by norm_num) R7_62 hI))
theorem C7_20 (hI : InvS (stOf [2, 2, 2])) : Cov 9999997 6377292 (stOf [2, 2, 2]).1 2 :=
  cov_split 9999997 6377292 2 1119 (stOf [2, 2, 2]) (by norm_num) hI L7_63
    (KR_trans 9999997 6377292 _ _ _ _ (KR_heavy 9999997 6377292 [2, 2, 2] 2 3 (by norm_num) (by norm_num) C7_14 hI)
    (KR_trans 9999997 6377292 _ _ _ _ (KR_heavy 9999997 6377292 [2, 2, 2] 3 4 (by norm_num) (by norm_num) C7_18 hI)
    (KR_trans 9999997 6377292 _ _ _ _ (KR_range 9999997 6377292 (stOf [2, 2, 2]) 1 4 5 (by norm_num) (by norm_num) R7_64 hI)
    (KR_trans 9999997 6377292 _ _ _ _ (KR_heavy 9999997 6377292 [2, 2, 2] 5 6 (by norm_num) (by norm_num) C7_19 hI)
    (KR_trans 9999997 6377292 _ _ _ _ (KR_range 9999997 6377292 (stOf [2, 2, 2]) 5 6 11 (by norm_num) (by norm_num) R7_65 hI)
    (KR_trans 9999997 6377292 _ _ _ _ (KR_range 9999997 6377292 (stOf [2, 2, 2]) 50 11 61 (by norm_num) (by norm_num) R7_66 hI)
    (KR_range 9999997 6377292 (stOf [2, 2, 2]) 1058 61 1119 (by norm_num) (by norm_num) R7_67 hI)))))))
theorem C7_21 (hI : InvS (stOf [2, 2, 3, 3, 3, 3])) : Cov 9999997 6377292 (stOf [2, 2, 3, 3, 3, 3]).1 3 :=
  cov_split 9999997 6377292 3 176 (stOf [2, 2, 3, 3, 3, 3]) (by norm_num) hI L7_68
    (KR_trans 9999997 6377292 _ _ _ _ (KR_range 9999997 6377292 (stOf [2, 2, 3, 3, 3, 3]) 14 3 17 (by norm_num) (by norm_num) R7_69 hI)
    (KR_range 9999997 6377292 (stOf [2, 2, 3, 3, 3, 3]) 159 17 176 (by norm_num) (by norm_num) R7_70 hI))
theorem C7_22 (hI : InvS (stOf [2, 2, 3, 3, 3])) : Cov 9999997 6377292 (stOf [2, 2, 3, 3, 3]).1 3 :=
  cov_split 9999997 6377292 3 305 (stOf [2, 2, 3, 3, 3]) (by norm_num) hI L7_71
    (KR_trans 9999997 6377292 _ _ _ _ (KR_heavy 9999997 6377292 [2, 2, 3, 3, 3] 3 4 (by norm_num) (by norm_num) C7_21 hI)
    (KR_trans 9999997 6377292 _ _ _ _ (KR_range 9999997 6377292 (stOf [2, 2, 3, 3, 3]) 13 4 17 (by norm_num) (by norm_num) R7_72 hI)
    (KR_range 9999997 6377292 (stOf [2, 2, 3, 3, 3]) 288 17 305 (by norm_num) (by norm_num) R7_73 hI)))
theorem C7_23 (hI : InvS (stOf [2, 2, 3, 3])) : Cov 9999997 6377292 (stOf [2, 2, 3, 3]).1 3 :=
  cov_split 9999997 6377292 3 528 (stOf [2, 2, 3, 3]) (by norm_num) hI L7_74
    (KR_trans 9999997 6377292 _ _ _ _ (KR_heavy 9999997 6377292 [2, 2, 3, 3] 3 4 (by norm_num) (by norm_num) C7_22 hI)
    (KR_trans 9999997 6377292 _ _ _ _ (KR_range 9999997 6377292 (stOf [2, 2, 3, 3]) 3 4 7 (by norm_num) (by norm_num) R7_75 hI)
    (KR_trans 9999997 6377292 _ _ _ _ (KR_range 9999997 6377292 (stOf [2, 2, 3, 3]) 6 7 13 (by norm_num) (by norm_num) R7_76 hI)
    (KR_range 9999997 6377292 (stOf [2, 2, 3, 3]) 515 13 528 (by norm_num) (by norm_num) R7_77 hI))))
theorem C7_24 (hI : InvS (stOf [2, 2, 3, 5])) : Cov 9999997 6377292 (stOf [2, 2, 3, 5]).1 5 :=
  cov_split 9999997 6377292 5 409 (stOf [2, 2, 3, 5]) (by norm_num) hI L7_78
    (KR_trans 9999997 6377292 _ _ _ _ (KR_range 9999997 6377292 (stOf [2, 2, 3, 5]) 6 5 11 (by norm_num) (by norm_num) R7_79 hI)
    (KR_range 9999997 6377292 (stOf [2, 2, 3, 5]) 398 11 409 (by norm_num) (by norm_num) R7_80 hI))
theorem C7_25 (hI : InvS (stOf [2, 2, 3, 7])) : Cov 9999997 6377292 (stOf [2, 2, 3, 7]).1 7 :=
  cov_split 9999997 6377292 7 346 (stOf [2, 2, 3, 7]) (by norm_num) hI L7_81
    (KR_trans 9999997 6377292 _ _ _ _ (KR_range 9999997 6377292 (stOf [2, 2, 3, 7]) 156 7 163 (by norm_num) (by norm_num) R7_82 hI)
    (KR_range 9999997 6377292 (stOf [2, 2, 3, 7]) 183 163 346 (by norm_num) (by norm_num) R7_83 hI))
theorem C7_26 (hI : InvS (stOf [2, 2, 3])) : Cov 9999997 6377292 (stOf [2, 2, 3]).1 3 :=
  cov_split 9999997 6377292 3 913 (stOf [2, 2, 3]) (by norm_num) hI L7_84
    (KR_trans 9999997 6377292 _ _ _ _ (KR_heavy 9999997 6377292 [2, 2, 3] 3 4 (by norm_num) (by norm_num) C7_23 hI)
    (KR_trans 9999997 6377292 _ _ _ _ (KR_range 9999997 6377292 (stOf [2, 2, 3]) 1 4 5 (by norm_num) (by norm_num) R7_85 hI)
    (KR_trans 9999997 6377292 _ _ _ _ (KR_heavy 9999997 6377292 [2, 2, 3] 5 6 (by norm_num) (by norm_num) C7_24 hI)
    (KR_trans 9999997 6377292 _ _ _ _ (KR_range 9999997 6377292 (stOf [2, 2, 3]) 1 6 7 (by norm_num) (by norm_num) R7_86 hI)
    (KR_trans 9999997 6377292 _ _ _ _ (KR_heavy 9999997 6377292 [2, 2, 3] 7 8 (by norm_num) (by norm_num) C7_25 hI)
    (KR_trans 9999997 6377292 _ _ _ _ (KR_range 9999997 6377292 (stOf [2, 2, 3]) 9 8 17 (by norm_num) (by norm_num) R7_87 hI)
    (KR_trans 9999997 6377292 _ _ _ _ (KR_range 9999997 6377292 (stOf [2, 2, 3]) 150 17 167 (by norm_num) (by norm_num) R7_88 hI)
    (KR_range 9999997 6377292 (stOf [2, 2, 3]) 746 167 913 (by norm_num) (by norm_num) R7_89 hI))))))))
theorem C7_27 (hI : InvS (stOf [2, 2, 5])) : Cov 9999997 6377292 (stOf [2, 2, 5]).1 5 :=
  cov_split 9999997 6377292 5 708 (stOf [2, 2, 5]) (by norm_num) hI L7_90
    (KR_trans 9999997 6377292 _ _ _ _ (KR_range 9999997 6377292 (stOf [2, 2, 5]) 2 5 7 (by norm_num) (by norm_num) R7_91 hI)
    (KR_trans 9999997 6377292 _ _ _ _ (KR_range 9999997 6377292 (stOf [2, 2, 5]) 30 7 37 (by norm_num) (by norm_num) R7_92 hI)
    (KR_range 9999997 6377292 (stOf [2, 2, 5]) 671 37 708 (by norm_num) (by norm_num) R7_93 hI)))
theorem C7_28 (hI : InvS (stOf [2, 2])) : Cov 9999997 6377292 (stOf [2, 2]).1 2 :=
  cov_split 9999997 6377292 2 1582 (stOf [2, 2]) (by norm_num) hI L7_94
    (KR_trans 9999997 6377292 _ _ _ _ (KR_heavy 9999997 6377292 [2, 2] 2 3 (by norm_num) (by norm_num) C7_20 hI)
    (KR_trans 9999997 6377292 _ _ _ _ (KR_heavy 9999997 6377292 [2, 2] 3 4 (by norm_num) (by norm_num) C7_26 hI)
    (KR_trans 9999997 6377292 _ _ _ _ (KR_range 9999997 6377292 (stOf [2, 2]) 1 4 5 (by norm_num) (by norm_num) R7_95 hI)
    (KR_trans 9999997 6377292 _ _ _ _ (KR_heavy 9999997 6377292 [2, 2] 5 6 (by norm_num) (by norm_num) C7_27 hI)
    (KR_trans 9999997 6377292 _ _ _ _ (KR_range 9999997 6377292 (stOf [2, 2]) 5 6 11 (by norm_num) (by norm_num) R7_96 hI)
    (KR_trans 9999997 6377292 _ _ _ _ (KR_range 9999997 6377292 (stOf [2, 2]) 12 11 23 (by norm_num) (by norm_num) R7_97 hI)
    (KR_range 9999997 6377292 (stOf [2, 2]) 1559 23 1582 (by norm_num) (by norm_num) R7_98 hI)))))))
theorem C7_29 (hI : InvS (stOf [2, 3, 3, 3, 3])) : Cov 9999997 6377292 (stOf [2, 3, 3, 3, 3]).1 3 :=
  cov_split 9999997 6377292 3 249 (stOf [2, 3, 3, 3, 3]) (by norm_num) hI L7_99
    (KR_trans 9999997 6377292 _ _ _ _ (KR_range 9999997 6377292 (stOf [2, 3, 3, 3, 3]) 4 3 7 (by norm_num) (by norm_num) R7_100 hI)
    (KR_range 9999997 6377292 (stOf [2, 3, 3, 3, 3]) 242 7 249 (by norm_num) (by norm_num) R7_101 hI))
theorem C7_30 (hI : InvS (stOf [2, 3, 3, 3])) : Cov 9999997 6377292 (stOf [2, 3, 3, 3]).1 3 :=
  cov_split 9999997 6377292 3 431 (stOf [2, 3, 3, 3]) (by norm_num) hI L7_102
    (KR_trans 9999997 6377292 _ _ _ _ (KR_heavy 9999997 6377292 [2, 3, 3, 3] 3 4 (by norm_num) (by norm_num) C7_29 hI)
    (KR_trans 9999997 6377292 _ _ _ _ (KR_range 9999997 6377292 (stOf [2, 3, 3, 3]) 7 4 11 (by norm_num) (by norm_num) R7_103 hI)
    (KR_range 9999997 6377292 (stOf [2, 3, 3, 3]) 420 11 431 (by norm_num) (by norm_num) R7_104 hI)))
theorem C7_31 (hI : InvS (stOf [2, 3, 3, 5])) : Cov 9999997 6377292 (stOf [2, 3, 3, 5]).1 5 :=
  cov_split 9999997 6377292 5 334 (stOf [2, 3, 3, 5]) (by norm_num) hI L7_105
    (KR_trans 9999997 6377292 _ _ _ _ (KR_range 9999997 6377292 (stOf [2, 3, 3, 5]) 134 5 139 (by norm_num) (by norm_num) R7_106 hI)
    (KR_range 9999997 6377292 (stOf [2, 3, 3, 5]) 195 139 334 (by norm_num) (by norm_num) R7_107 hI))
theorem C7_32 (hI : InvS (stOf [2, 3, 3])) : Cov 9999997 6377292 (stOf [2, 3, 3]).1 3 :=
  cov_split 9999997 6377292 3 746 (stOf [2, 3, 3]) (by norm_num) hI L7_108
    (KR_trans 9999997 6377292 _ _ _ _ (KR_heavy 9999997 6377292 [2, 3, 3] 3 4 (by norm_num) (by norm_num) C7_30 hI)
    (KR_trans 9999997 6377292 _ _ _ _ (KR_range 9999997 6377292 (stOf [2, 3, 3]) 1 4 5 (by norm_num) (by norm_num) R7_109 hI)
    (KR_trans 9999997 6377292 _ _ _ _ (KR_heavy 9999997 6377292 [2, 3, 3] 5 6 (by norm_num) (by norm_num) C7_31 hI)
    (KR_trans 9999997 6377292 _ _ _ _ (KR_range 9999997 6377292 (stOf [2, 3, 3]) 7 6 13 (by norm_num) (by norm_num) R7_110 hI)
    (KR_trans 9999997 6377292 _ _ _ _ (KR_range 9999997 6377292 (stOf [2, 3, 3]) 696 13 709 (by norm_num) (by norm_num) R7_111 hI)
    (KR_range 9999997 6377292 (stOf [2, 3, 3]) 37 709 746 (by norm_num) (by norm_num) R7_112 hI))))))
theorem C7_33 (hI : InvS (stOf [2, 3, 5])) : Cov 9999997 6377292 (stOf [2, 3, 5]).1 5 :=
  cov_split 9999997 6377292 5 578 (stOf [2, 3, 5]) (by norm_num) hI L7_113
    (KR_trans 9999997 6377292 _ _ _ _ (KR_range 9999997 6377292 (stOf [2, 3, 5]) 2 5 7 (by norm_num) (by norm_num) R7_114 hI)
    (KR_trans 9999997 6377292 _ _ _ _ (KR_range 9999997 6377292 (stOf [2, 3, 5]) 36 7 43 (by norm_num) (by norm_num) R7_115 hI)
    (KR_range 9999997 6377292 (stOf [2, 3, 5]) 535 43 578 (by norm_num) (by norm_num) R7_116 hI)))
theorem C7_34 (hI : InvS (stOf [2, 3, 7])) : Cov 9999997 6377292 (stOf [2, 3, 7]).1 7 :=
  cov_split 9999997 6377292 7 488 (stOf [2, 3, 7]) (by norm_num) hI L7_117
    (KR_trans 9999997 6377292 _ _ _ _ (KR_range 9999997 6377292 (stOf [2, 3, 7]) 150 7 157 (by norm_num) (by norm_num) R7_118 hI)
    (KR_range 9999997 6377292 (stOf [2, 3, 7]) 331 157 488 (by norm_num) (by norm_num) R7_119 hI))
theorem C7_35 (hI : InvS (stOf [2, 3])) : Cov 9999997 6377292 (stOf [2, 3]).1 3 :=
  cov_split 9999997 6377292 3 1291 (stOf [2, 3]) (by norm_num) hI L7_120
    (KR_trans 9999997 6377292 _ _ _ _ (KR_heavy 9999997 6377292 [2, 3] 3 4 (by norm_num) (by norm_num) C7_32 hI)
    (KR_trans 9999997 6377292 _ _ _ _ (KR_range 9999997 6377292 (stOf [2, 3]) 1 4 5 (by norm_num) (by norm_num) R7_121 hI)
    (KR_trans 9999997 6377292 _ _ _ _ (KR_heavy 9999997 6377292 [2, 3] 5 6 (by norm_num) (by norm_num) C7_33 hI)
    (KR_trans 9999997 6377292 _ _ _ _ (KR_range 9999997 6377292 (stOf [2, 3]) 1 6 7 (by norm_num) (by norm_num) R7_122 hI)
    (KR_trans 9999997 6377292 _ _ _ _ (KR_heavy 9999997 6377292 [2, 3] 7 8 (by norm_num) (by norm_num) C7_34 hI)
    (KR_trans 9999997 6377292 _ _ _ _ (KR_range 9999997 6377292 (stOf [2, 3]) 9 8 17 (by norm_num) (by norm_num) R7_123 hI)
    (KR_trans 9999997 6377292 _ _ _ _ (KR_range 9999997 6377292 (stOf [2, 3]) 56 17 73 (by norm_num) (by norm_num) R7_124 hI)
    (KR_range 9999997 6377292 (stOf [2, 3]) 1218 73 1291 (by norm_num) (by norm_num) R7_125 hI))))))))
theorem C7_36 (hI : InvS (stOf [2, 5])) : Cov 9999997 6377292 (stOf [2, 5]).1 5 :=
  cov_split 9999997 6377292 5 1000 (stOf [2, 5]) (by norm_num) hI L7_126
    (KR_trans 9999997 6377292 _ _ _ _ (KR_range 9999997 6377292 (stOf [2, 5]) 2 5 7 (by norm_num) (by norm_num) R7_127 hI)
    (KR_trans 9999997 6377292 _ _ _ _ (KR_range 9999997 6377292 (stOf [2, 5]) 10 7 17 (by norm_num) (by norm_num) R7_128 hI)
    (KR_range 9999997 6377292 (stOf [2, 5]) 983 17 1000 (by norm_num) (by norm_num) R7_129 hI)))
theorem C7_37 (hI : InvS (stOf [2, 7])) : Cov 9999997 6377292 (stOf [2, 7]).1 7 :=
  cov_split 9999997 6377292 7 846 (stOf [2, 7]) (by norm_num) hI L7_130
    (KR_trans 9999997 6377292 _ _ _ _ (KR_range 9999997 6377292 (stOf [2, 7]) 16 7 23 (by norm_num) (by norm_num) R7_131 hI)
    (KR_range 9999997 6377292 (stOf [2, 7]) 823 23 846 (by norm_num) (by norm_num) R7_132 hI))
theorem C7_38 (hI : InvS (stOf [2])) : Cov 9999997 6377292 (stOf [2]).1 2 :=
  cov_split 9999997 6377292 2 2237 (stOf [2]) (by norm_num) hI L7_133
    (KR_trans 9999997 6377292 _ _ _ _ (KR_heavy 9999997 6377292 [2] 2 3 (by norm_num) (by norm_num) C7_28 hI)
    (KR_trans 9999997 6377292 _ _ _ _ (KR_heavy 9999997 6377292 [2] 3 4 (by norm_num) (by norm_num) C7_35 hI)
    (KR_trans 9999997 6377292 _ _ _ _ (KR_range 9999997 6377292 (stOf [2]) 1 4 5 (by norm_num) (by norm_num) R7_134 hI)
    (KR_trans 9999997 6377292 _ _ _ _ (KR_heavy 9999997 6377292 [2] 5 6 (by norm_num) (by norm_num) C7_36 hI)
    (KR_trans 9999997 6377292 _ _ _ _ (KR_range 9999997 6377292 (stOf [2]) 1 6 7 (by norm_num) (by norm_num) R7_135 hI)
    (KR_trans 9999997 6377292 _ _ _ _ (KR_heavy 9999997 6377292 [2] 7 8 (by norm_num) (by norm_num) C7_37 hI)
    (KR_trans 9999997 6377292 _ _ _ _ (KR_range 9999997 6377292 (stOf [2]) 9 8 17 (by norm_num) (by norm_num) R7_136 hI)
    (KR_range 9999997 6377292 (stOf [2]) 2220 17 2237 (by norm_num) (by norm_num) R7_137 hI))))))))
theorem C7_39 (hI : InvS (stOf [3, 3, 3, 3])) : Cov 9999997 6377292 (stOf [3, 3, 3, 3]).1 3 :=
  cov_split 9999997 6377292 3 352 (stOf [3, 3, 3, 3]) (by norm_num) hI L7_138
    (KR_trans 9999997 6377292 _ _ _ _ (KR_range 9999997 6377292 (stOf [3, 3, 3, 3]) 28 3 31 (by norm_num) (by norm_num) R7_139 hI)
    (KR_range 9999997 6377292 (stOf [3, 3, 3, 3]) 321 31 352 (by norm_num) (by norm_num) R7_140 hI))
theorem C7_40 (hI : InvS (stOf [3, 3, 3])) : Cov 9999997 6377292 (stOf [3, 3, 3]).1 3 :=
  cov_split 9999997 6377292 3 609 (stOf [3, 3, 3]) (by norm_num) hI L7_141
    (KR_trans 9999997 6377292 _ _ _ _ (KR_heavy 9999997 6377292 [3, 3, 3] 3 4 (by norm_num) (by norm_num) C7_39 hI)
    (KR_trans 9999997 6377292 _ _ _ _ (KR_range 9999997 6377292 (stOf [3, 3, 3]) 19 4 23 (by norm_num) (by norm_num) R7_142 hI)
    (KR_range 9999997 6377292 (stOf [3, 3, 3]) 586 23 609 (by norm_num) (by norm_num) R7_143 hI)))
theorem C7_41 (hI : InvS (stOf [3, 3, 5])) : Cov 9999997 6377292 (stOf [3, 3, 5]).1 5 :=
  cov_split 9999997 6377292 5 472 (stOf [3, 3, 5]) (by norm_num) hI L7_144
    (KR_trans 9999997 6377292 _ _ _ _ (KR_range 9999997 6377292 (stOf [3, 3, 5]) 344 5 349 (by norm_num) (by norm_num) R7_145 hI)
    (KR_range 9999997 6377292 (stOf [3, 3, 5]) 123 349 472 (by norm_num) (by norm_num) R7_146 hI))
theorem C7_42 (hI : InvS (stOf [3, 3])) : Cov 9999997 6377292 (stOf [3, 3]).1 3 :=
  cov_split 9999997 6377292 3 1055 (stOf [3, 3]) (by norm_num) hI L7_147
    (KR_trans 9999997 6377292 _ _ _ _ (KR_heavy 9999997 6377292 [3, 3] 3 4 (by norm_num) (by norm_num) C7_40 hI)
    (KR_trans 9999997 6377292 _ _ _ _ (KR_range 9999997 6377292 (stOf [3, 3]) 1 4 5 (by norm_num) (by norm_num) R7_148 hI)
    (KR_trans 9999997 6377292 _ _ _ _ (KR_heavy 9999997 6377292 [3, 3] 5 6 (by norm_num) (by norm_num) C7_41 hI)
    (KR_trans 9999997 6377292 _ _ _ _ (KR_range 9999997 6377292 (stOf [3, 3]) 55 6 61 (by norm_num) (by norm_num) R7_149 hI)
    (KR_range 9999997 6377292 (stOf [3, 3]) 994 61 1055 (by norm_num) (by norm_num) R7_150 hI)))))
theorem C7_43 (hI : InvS (stOf [3, 5])) : Cov 9999997 6377292 (stOf [3, 5]).1 5 :=
  cov_split 9999997 6377292 5 817 (stOf [3, 5]) (by norm_num) hI L7_151
    (KR_trans 9999997 6377292 _ _ _ _ (KR_range 9999997 6377292 (stOf [3, 5]) 6 5 11 (by norm_num) (by norm_num) R7_152 hI)
    (KR_range 9999997 6377292 (stOf [3, 5]) 806 11 817 (by norm_num) (by norm_num) R7_153 hI))
theorem C7_44 (hI : InvS (stOf [3])) : Cov 9999997 6377292 (stOf [3]).1 3 :=
  cov_split 9999997 6377292 3 1826 (stOf [3]) (by norm_num) hI L7_154
    (KR_trans 9999997 6377292 _ _ _ _ (KR_heavy 9999997 6377292 [3] 3 4 (by norm_num) (by norm_num) C7_42 hI)
    (KR_trans 9999997 6377292 _ _ _ _ (KR_range 9999997 6377292 (stOf [3]) 1 4 5 (by norm_num) (by norm_num) R7_155 hI)
    (KR_trans 9999997 6377292 _ _ _ _ (KR_heavy 9999997 6377292 [3] 5 6 (by norm_num) (by norm_num) C7_43 hI)
    (KR_trans 9999997 6377292 _ _ _ _ (KR_range 9999997 6377292 (stOf [3]) 11 6 17 (by norm_num) (by norm_num) R7_156 hI)
    (KR_range 9999997 6377292 (stOf [3]) 1809 17 1826 (by norm_num) (by norm_num) R7_157 hI)))))
theorem C7_45 (hI : InvS (stOf [5])) : Cov 9999997 6377292 (stOf [5]).1 5 :=
  cov_split 9999997 6377292 5 1415 (stOf [5]) (by norm_num) hI L7_158
    (KR_trans 9999997 6377292 _ _ _ _ (KR_range 9999997 6377292 (stOf [5]) 8 5 13 (by norm_num) (by norm_num) R7_159 hI)
    (KR_range 9999997 6377292 (stOf [5]) 1402 13 1415 (by norm_num) (by norm_num) R7_160 hI))
theorem C7_46 (hI : InvS (stOf [])) : Cov 9999997 6377292 (stOf []).1 2 :=
  cov_split 9999997 6377292 2 3163 (stOf []) (by norm_num) hI L7_161
    (KR_trans 9999997 6377292 _ _ _ _ (KR_heavy 9999997 6377292 [] 2 3 (by norm_num) (by norm_num) C7_38 hI)
    (KR_trans 9999997 6377292 _ _ _ _ (KR_heavy 9999997 6377292 [] 3 4 (by norm_num) (by norm_num) C7_44 hI)
    (KR_trans 9999997 6377292 _ _ _ _ (KR_range 9999997 6377292 (stOf []) 1 4 5 (by norm_num) (by norm_num) R7_162 hI)
    (KR_trans 9999997 6377292 _ _ _ _ (KR_heavy 9999997 6377292 [] 5 6 (by norm_num) (by norm_num) C7_45 hI)
    (KR_trans 9999997 6377292 _ _ _ _ (KR_range 9999997 6377292 (stOf []) 11 6 17 (by norm_num) (by norm_num) R7_163 hI)
    (KR_range 9999997 6377292 (stOf []) 3146 17 3163 (by norm_num) (by norm_num) R7_164 hI))))))
theorem hT7 : 6377292 ≤ dps (10 ^ 7 - 2) := le_trans (by norm_num) (Digit93811.two_main 6)

end A93811Blocks

theorem OMA.solution : OMA.R_oeis_a093811_R1_H3_R1_H1_R1.H1 := by
  intro k h5 h7
  interval_cases k
  · exact A93811Blocks.final _ 99997 78732 (by norm_num) (by norm_num) A93811Blocks.hT5 (by norm_num) (A93811Blocks.C5_2 A93811Blocks.inv_nil)
  · exact A93811Blocks.final _ 999997 708588 (by norm_num) (by norm_num) A93811Blocks.hT6 (by norm_num) (A93811Blocks.C6_10 A93811Blocks.inv_nil)
  · exact A93811Blocks.final _ 9999997 6377292 (by norm_num) (by norm_num) A93811Blocks.hT7 (by norm_num) (A93811Blocks.C7_46 A93811Blocks.inv_nil)
