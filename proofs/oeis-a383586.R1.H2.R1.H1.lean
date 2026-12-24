import OMAReductions.R_oeis_a383586_R1_H2_R1

-- Step oeis-a383586.R1.H2.R1.H1: tails of depths 3, 5 and 6.
-- Far tails: reservoir_tail and bad_state of the merged reduction (@dzako, @Air-crypto).
-- Near ranges: one witness family (x,y,z,W) per W-interval; a paired search over the two
-- interval ends refutes every state in between (pours preserve convex combinations).

namespace OMA.A383586T
open OMA.S_oeis_a383586

def fchk : ℕ → ℕ → ℕ → ℕ → ℕ → Bool := Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ → Bool)
  (fun x y z w => x == 0 || y == 0 || z == 0 || w == 0 || x == y || x == z || x == w || y == z || y == w || z == w)
  (fun _ rec x y z w => (x == 0 || y == 0 || z == 0 || w == 0) || (decide (x ≤ y) && rec (2*x) (y-x) z w ||
  decide (x ≤ z) && rec (2*x) y (z-x) w ||
  decide (x ≤ w) && rec (2*x) y z (w-x) ||
  decide (y ≤ x) && rec (x-y) (2*y) z w ||
  decide (y ≤ z) && rec x (2*y) (z-y) w ||
  decide (y ≤ w) && rec x (2*y) z (w-y) ||
  decide (z ≤ x) && rec (x-z) y (2*z) w ||
  decide (z ≤ y) && rec x (y-z) (2*z) w ||
  decide (z ≤ w) && rec x y (2*z) (w-z) ||
  decide (w ≤ x) && rec (x-w) y z (2*w) ||
  decide (w ≤ y) && rec x (y-w) z (2*w) ||
  decide (w ≤ z) && rec x y (z-w) (2*w)))

lemma fchk_zero (x y z w : ℕ) : fchk 0 x y z w = (x == 0 || y == 0 || z == 0 || w == 0 || x == y || x == z || x == w || y == z || y == w || z == w) := rfl

lemma fchk_succ (k x y z w : ℕ) : fchk (k+1) x y z w =
    ((x == 0 || y == 0 || z == 0 || w == 0) || (decide (x ≤ y) && fchk k (2*x) (y-x) z w ||
  decide (x ≤ z) && fchk k (2*x) y (z-x) w ||
  decide (x ≤ w) && fchk k (2*x) y z (w-x) ||
  decide (y ≤ x) && fchk k (x-y) (2*y) z w ||
  decide (y ≤ z) && fchk k x (2*y) (z-y) w ||
  decide (y ≤ w) && fchk k x (2*y) z (w-y) ||
  decide (z ≤ x) && fchk k (x-z) y (2*z) w ||
  decide (z ≤ y) && fchk k x (y-z) (2*z) w ||
  decide (z ≤ w) && fchk k x y (2*z) (w-z) ||
  decide (w ≤ x) && fchk k (x-w) y z (2*w) ||
  decide (w ≤ y) && fchk k x (y-w) z (2*w) ||
  decide (w ≤ z) && fchk k x y (z-w) (2*w))) := rfl

def pchk : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool := Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool)
  (fun x y z w x' y' z' w' => (Nat.beq x 0 || Nat.beq y 0 || Nat.beq z 0 || Nat.beq w 0 || Nat.beq x' 0 || Nat.beq y' 0 || Nat.beq z' 0 || Nat.beq w' 0) || !((Nat.blt x y && Nat.blt x' y') || (Nat.blt y x && Nat.blt y' x')) || !((Nat.blt x z && Nat.blt x' z') || (Nat.blt z x && Nat.blt z' x')) || !((Nat.blt x w && Nat.blt x' w') || (Nat.blt w x && Nat.blt w' x')) || !((Nat.blt y z && Nat.blt y' z') || (Nat.blt z y && Nat.blt z' y')) || !((Nat.blt y w && Nat.blt y' w') || (Nat.blt w y && Nat.blt w' y')) || !((Nat.blt z w && Nat.blt z' w') || (Nat.blt w z && Nat.blt w' z')))
  (fun _ rec x y z w x' y' z' w' => (Nat.beq x 0 || Nat.beq y 0 || Nat.beq z 0 || Nat.beq w 0 || Nat.beq x' 0 || Nat.beq y' 0 || Nat.beq z' 0 || Nat.beq w' 0) || ((bif Nat.ble x y then (bif Nat.ble x' y' then rec (2*x) (y-x) z w (2*x') (y'-x') z' w' else true) else Nat.ble x' y') ||
    (bif Nat.ble x z then (bif Nat.ble x' z' then rec (2*x) y (z-x) w (2*x') y' (z'-x') w' else true) else Nat.ble x' z') ||
    (bif Nat.ble x w then (bif Nat.ble x' w' then rec (2*x) y z (w-x) (2*x') y' z' (w'-x') else true) else Nat.ble x' w') ||
    (bif Nat.ble y x then (bif Nat.ble y' x' then rec (x-y) (2*y) z w (x'-y') (2*y') z' w' else true) else Nat.ble y' x') ||
    (bif Nat.ble y z then (bif Nat.ble y' z' then rec x (2*y) (z-y) w x' (2*y') (z'-y') w' else true) else Nat.ble y' z') ||
    (bif Nat.ble y w then (bif Nat.ble y' w' then rec x (2*y) z (w-y) x' (2*y') z' (w'-y') else true) else Nat.ble y' w') ||
    (bif Nat.ble z x then (bif Nat.ble z' x' then rec (x-z) y (2*z) w (x'-z') y' (2*z') w' else true) else Nat.ble z' x') ||
    (bif Nat.ble z y then (bif Nat.ble z' y' then rec x (y-z) (2*z) w x' (y'-z') (2*z') w' else true) else Nat.ble z' y') ||
    (bif Nat.ble z w then (bif Nat.ble z' w' then rec x y (2*z) (w-z) x' y' (2*z') (w'-z') else true) else Nat.ble z' w') ||
    (bif Nat.ble w x then (bif Nat.ble w' x' then rec (x-w) y z (2*w) (x'-w') y' z' (2*w') else true) else Nat.ble w' x') ||
    (bif Nat.ble w y then (bif Nat.ble w' y' then rec x (y-w) z (2*w) x' (y'-w') z' (2*w') else true) else Nat.ble w' y') ||
    (bif Nat.ble w z then (bif Nat.ble w' z' then rec x y (z-w) (2*w) x' y' (z'-w') (2*w') else true) else Nat.ble w' z')))

lemma pchk_zero (x y z w x' y' z' w' : ℕ) : pchk 0 x y z w x' y' z' w' = ((Nat.beq x 0 || Nat.beq y 0 || Nat.beq z 0 || Nat.beq w 0 || Nat.beq x' 0 || Nat.beq y' 0 || Nat.beq z' 0 || Nat.beq w' 0) || !((Nat.blt x y && Nat.blt x' y') || (Nat.blt y x && Nat.blt y' x')) || !((Nat.blt x z && Nat.blt x' z') || (Nat.blt z x && Nat.blt z' x')) || !((Nat.blt x w && Nat.blt x' w') || (Nat.blt w x && Nat.blt w' x')) || !((Nat.blt y z && Nat.blt y' z') || (Nat.blt z y && Nat.blt z' y')) || !((Nat.blt y w && Nat.blt y' w') || (Nat.blt w y && Nat.blt w' y')) || !((Nat.blt z w && Nat.blt z' w') || (Nat.blt w z && Nat.blt w' z'))) := rfl

lemma pchk_succ (k x y z w x' y' z' w' : ℕ) : pchk (k+1) x y z w x' y' z' w' =
    ((Nat.beq x 0 || Nat.beq y 0 || Nat.beq z 0 || Nat.beq w 0 || Nat.beq x' 0 || Nat.beq y' 0 || Nat.beq z' 0 || Nat.beq w' 0) || ((bif Nat.ble x y then (bif Nat.ble x' y' then pchk k (2*x) (y-x) z w (2*x') (y'-x') z' w' else true) else Nat.ble x' y') ||
    (bif Nat.ble x z then (bif Nat.ble x' z' then pchk k (2*x) y (z-x) w (2*x') y' (z'-x') w' else true) else Nat.ble x' z') ||
    (bif Nat.ble x w then (bif Nat.ble x' w' then pchk k (2*x) y z (w-x) (2*x') y' z' (w'-x') else true) else Nat.ble x' w') ||
    (bif Nat.ble y x then (bif Nat.ble y' x' then pchk k (x-y) (2*y) z w (x'-y') (2*y') z' w' else true) else Nat.ble y' x') ||
    (bif Nat.ble y z then (bif Nat.ble y' z' then pchk k x (2*y) (z-y) w x' (2*y') (z'-y') w' else true) else Nat.ble y' z') ||
    (bif Nat.ble y w then (bif Nat.ble y' w' then pchk k x (2*y) z (w-y) x' (2*y') z' (w'-y') else true) else Nat.ble y' w') ||
    (bif Nat.ble z x then (bif Nat.ble z' x' then pchk k (x-z) y (2*z) w (x'-z') y' (2*z') w' else true) else Nat.ble z' x') ||
    (bif Nat.ble z y then (bif Nat.ble z' y' then pchk k x (y-z) (2*z) w x' (y'-z') (2*z') w' else true) else Nat.ble z' y') ||
    (bif Nat.ble z w then (bif Nat.ble z' w' then pchk k x y (2*z) (w-z) x' y' (2*z') (w'-z') else true) else Nat.ble z' w') ||
    (bif Nat.ble w x then (bif Nat.ble w' x' then pchk k (x-w) y z (2*w) (x'-w') y' z' (2*w') else true) else Nat.ble w' x') ||
    (bif Nat.ble w y then (bif Nat.ble w' y' then pchk k x (y-w) z (2*w) x' (y'-w') z' (2*w') else true) else Nat.ble w' y') ||
    (bif Nat.ble w z then (bif Nat.ble w' z' then pchk k x y (z-w) (2*w) x' y' (z'-w') (2*w') else true) else Nat.ble w' z'))) := rfl

def cchk : ℕ → ℕ → ℕ → ℕ → ℕ → Bool := Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ → Bool)
  (fun x y z w => Nat.beq x 0 || Nat.beq y 0 || Nat.beq z 0 || Nat.beq w 0 || Nat.beq x y || Nat.beq x z || Nat.beq x w || Nat.beq y z || Nat.beq y w || Nat.beq z w)
  (fun _ rec x y z w => (Nat.beq x 0 || Nat.beq y 0 || Nat.beq z 0 || Nat.beq w 0) || ((bif Nat.ble x y then rec (2*x) (y-x) z w else false) ||
    (bif Nat.ble x z then rec (2*x) y (z-x) w else false) ||
    (bif Nat.ble x w then rec (2*x) y z (w-x) else false) ||
    (bif Nat.ble y x then rec (x-y) (2*y) z w else false) ||
    (bif Nat.ble y z then rec x (2*y) (z-y) w else false) ||
    (bif Nat.ble y w then rec x (2*y) z (w-y) else false) ||
    (bif Nat.ble z x then rec (x-z) y (2*z) w else false) ||
    (bif Nat.ble z y then rec x (y-z) (2*z) w else false) ||
    (bif Nat.ble z w then rec x y (2*z) (w-z) else false) ||
    (bif Nat.ble w x then rec (x-w) y z (2*w) else false) ||
    (bif Nat.ble w y then rec x (y-w) z (2*w) else false) ||
    (bif Nat.ble w z then rec x y (z-w) (2*w) else false)))

lemma cchk_zero (x y z w : ℕ) : cchk 0 x y z w = (Nat.beq x 0 || Nat.beq y 0 || Nat.beq z 0 || Nat.beq w 0 || Nat.beq x y || Nat.beq x z || Nat.beq x w || Nat.beq y z || Nat.beq y w || Nat.beq z w) := rfl

lemma cchk_succ (k x y z w : ℕ) : cchk (k+1) x y z w =
    ((Nat.beq x 0 || Nat.beq y 0 || Nat.beq z 0 || Nat.beq w 0) || ((bif Nat.ble x y then cchk k (2*x) (y-x) z w else false) ||
    (bif Nat.ble x z then cchk k (2*x) y (z-x) w else false) ||
    (bif Nat.ble x w then cchk k (2*x) y z (w-x) else false) ||
    (bif Nat.ble y x then cchk k (x-y) (2*y) z w else false) ||
    (bif Nat.ble y z then cchk k x (2*y) (z-y) w else false) ||
    (bif Nat.ble y w then cchk k x (2*y) z (w-y) else false) ||
    (bif Nat.ble z x then cchk k (x-z) y (2*z) w else false) ||
    (bif Nat.ble z y then cchk k x (y-z) (2*z) w else false) ||
    (bif Nat.ble z w then cchk k x y (2*z) (w-z) else false) ||
    (bif Nat.ble w x then cchk k (x-w) y z (2*w) else false) ||
    (bif Nat.ble w y then cchk k x (y-w) z (2*w) else false) ||
    (bif Nat.ble w z then cchk k x y (z-w) (2*w) else false))) := rfl

lemma zero_ok {a a' A s t : ℕ} (hs : 0 < s + t) (hA : (s+t)*A = s*a + t*a')
    (h : Nat.beq a 0 = false) (h' : Nat.beq a' 0 = false) : (A == 0) = false := by
  have ha := Nat.ne_of_beq_eq_false h
  have ha' := Nat.ne_of_beq_eq_false h'
  rw [beq_eq_false_iff_ne]
  intro hA0
  subst hA0
  have h1 : s * a = 0 := by omega
  have h2 : t * a' = 0 := by omega
  rcases Nat.mul_eq_zero.mp h1 with h1 | h1 <;> rcases Nat.mul_eq_zero.mp h2 with h2 | h2 <;> omega

lemma lt_ok {a a' b b' A B s t : ℕ} (hs : 0 < s + t) (hA : (s+t)*A = s*a + t*a')
    (hB : (s+t)*B = s*b + t*b') (h : a < b) (h' : a' < b') : A < B := by
  have key : (s+t)*A < (s+t)*B := by
    rw [hA, hB]
    rcases Nat.eq_zero_or_pos s with hs0 | hs0
    · subst hs0
      have ht : 0 < t := by omega
      simp only [zero_mul, zero_add]
      exact Nat.mul_lt_mul_of_pos_left h' ht
    · have h1 : s * a < s * b := Nat.mul_lt_mul_of_pos_left h hs0
      have h2 : t * a' ≤ t * b' := Nat.mul_le_mul_left t h'.le
      omega
  exact Nat.lt_of_mul_lt_mul_left key

lemma sep_ok {a a' b b' A B s t : ℕ} (hs : 0 < s + t) (hA : (s+t)*A = s*a + t*a')
    (hB : (s+t)*B = s*b + t*b')
    (h : (!((Nat.blt a b && Nat.blt a' b') || (Nat.blt b a && Nat.blt b' a'))) = false) :
    (A == B) = false := by
  simp only [Bool.not_eq_false', Bool.or_eq_true, Bool.and_eq_true, Nat.blt_eq] at h
  rw [beq_eq_false_iff_ne]
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have := lt_ok hs hA hB h1 h2; omega
  · have := lt_ok hs hB hA h1 h2; omega

lemma mv_ok {a a' b b' A B s t : ℕ} {r R : Bool} (hs : 0 < s + t)
    (hA : (s+t)*A = s*a + t*a') (hB : (s+t)*B = s*b + t*b')
    (h : (bif Nat.ble a b then (bif Nat.ble a' b' then r else true) else Nat.ble a' b') = false)
    (ih : r = false → (s+t)*(2*A) = s*(2*a) + t*(2*a') →
      (s+t)*(B-A) = s*(b-a) + t*(b'-a') → R = false) :
    (decide (A ≤ B) && R) = false := by
  cases hab : Nat.ble a b
  · cases hab' : Nat.ble a' b'
    · have h1 : b < a := Nat.lt_of_not_le (fun e => by rw [Nat.ble_eq_true_of_le e] at hab; cases hab)
      have h2 : b' < a' := Nat.lt_of_not_le (fun e => by rw [Nat.ble_eq_true_of_le e] at hab'; cases hab')
      have hlt := lt_ok hs hB hA h1 h2
      have hd : decide (A ≤ B) = false := decide_eq_false (by omega)
      rw [hd, Bool.false_and]
    · rw [hab, hab'] at h
      simp at h
  · cases hab' : Nat.ble a' b'
    · rw [hab, hab'] at h
      simp at h
    · rw [hab, hab'] at h
      simp only [cond_true] at h
      have h1 : a ≤ b := Nat.le_of_ble_eq_true hab
      have h2 : a' ≤ b' := Nat.le_of_ble_eq_true hab'
      obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le h1
      obtain ⟨u', rfl⟩ := Nat.exists_eq_add_of_le h2
      have hle : A ≤ B := by
        have hm : (s+t)*A ≤ (s+t)*B := by rw [hA, hB]; nlinarith
        exact Nat.le_of_mul_le_mul_left hm hs
      obtain ⟨v, rfl⟩ := Nat.exists_eq_add_of_le hle
      have e1 : (s+t)*(2*A) = s*(2*a) + t*(2*a') := by
        rw [show (s+t)*(2*A) = 2*((s+t)*A) by ring, hA]; ring
      have e2 : (s+t)*(A+v-A) = s*(a+u-a) + t*(a'+u'-a') := by
        simp only [Nat.add_sub_cancel_left]
        nlinarith [hA, hB]
      rw [ih h e1 e2, Bool.and_false]

theorem psound (k : ℕ) : ∀ (x y z w x' y' z' w' X Y Z W s t : ℕ), 0 < s + t →
    (s+t)*X = s*x + t*x' → (s+t)*Y = s*y + t*y' → (s+t)*Z = s*z + t*z' → (s+t)*W = s*w + t*w' →
    pchk k x y z w x' y' z' w' = false → fchk k X Y Z W = false := by
  induction k with
  | zero =>
    intro x y z w x' y' z' w' X Y Z W s t hs hX hY hZ hW hp
    rw [pchk_zero] at hp
    rw [fchk_zero]
    simp only [Bool.or_eq_false_iff, and_assoc] at hp ⊢
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, s01, s02, s03, s12, s13, s23⟩ := hp
    exact ⟨zero_ok hs hX h1 h5, zero_ok hs hY h2 h6, zero_ok hs hZ h3 h7, zero_ok hs hW h4 h8,
      sep_ok hs hX hY s01, sep_ok hs hX hZ s02, sep_ok hs hX hW s03,
      sep_ok hs hY hZ s12, sep_ok hs hY hW s13, sep_ok hs hZ hW s23⟩
  | succ k ih =>
    intro x y z w x' y' z' w' X Y Z W s t hs hX hY hZ hW hp
    rw [pchk_succ] at hp
    rw [fchk_succ]
    simp only [Bool.or_eq_false_iff, and_assoc] at hp ⊢
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, m01, m02, m03, m10, m12, m13, m20, m21, m23, m30, m31, m32⟩ := hp
    refine ⟨zero_ok hs hX h1 h5, zero_ok hs hY h2 h6, zero_ok hs hZ h3 h7, zero_ok hs hW h4 h8,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact mv_ok hs hX hY m01 (fun hr e1 e2 => ih (2*x) (y-x) z w (2*x') (y'-x') z' w' (2*X) (Y-X) Z W s t hs e1 e2 hZ hW hr)
    · exact mv_ok hs hX hZ m02 (fun hr e1 e2 => ih (2*x) y (z-x) w (2*x') y' (z'-x') w' (2*X) Y (Z-X) W s t hs e1 hY e2 hW hr)
    · exact mv_ok hs hX hW m03 (fun hr e1 e2 => ih (2*x) y z (w-x) (2*x') y' z' (w'-x') (2*X) Y Z (W-X) s t hs e1 hY hZ e2 hr)
    · exact mv_ok hs hY hX m10 (fun hr e1 e2 => ih (x-y) (2*y) z w (x'-y') (2*y') z' w' (X-Y) (2*Y) Z W s t hs e2 e1 hZ hW hr)
    · exact mv_ok hs hY hZ m12 (fun hr e1 e2 => ih x (2*y) (z-y) w x' (2*y') (z'-y') w' X (2*Y) (Z-Y) W s t hs hX e1 e2 hW hr)
    · exact mv_ok hs hY hW m13 (fun hr e1 e2 => ih x (2*y) z (w-y) x' (2*y') z' (w'-y') X (2*Y) Z (W-Y) s t hs hX e1 hZ e2 hr)
    · exact mv_ok hs hZ hX m20 (fun hr e1 e2 => ih (x-z) y (2*z) w (x'-z') y' (2*z') w' (X-Z) Y (2*Z) W s t hs e2 hY e1 hW hr)
    · exact mv_ok hs hZ hY m21 (fun hr e1 e2 => ih x (y-z) (2*z) w x' (y'-z') (2*z') w' X (Y-Z) (2*Z) W s t hs hX e2 e1 hW hr)
    · exact mv_ok hs hZ hW m23 (fun hr e1 e2 => ih x y (2*z) (w-z) x' y' (2*z') (w'-z') X Y (2*Z) (W-Z) s t hs hX hY e1 e2 hr)
    · exact mv_ok hs hW hX m30 (fun hr e1 e2 => ih (x-w) y z (2*w) (x'-w') y' z' (2*w') (X-W) Y Z (2*W) s t hs e2 hY hZ e1 hr)
    · exact mv_ok hs hW hY m31 (fun hr e1 e2 => ih x (y-w) z (2*w) x' (y'-w') z' (2*w') X (Y-W) Z (2*W) s t hs hX e2 hZ e1 hr)
    · exact mv_ok hs hW hZ m32 (fun hr e1 e2 => ih x y (z-w) (2*w) x' y' (z'-w') (2*w') X Y (Z-W) (2*W) s t hs hX hY e2 e1 hr)

lemma piece_ok (k x y z W0 W1 W : ℕ) (h : pchk k x y z W0 x y z W1 = false) (h0 : W0 ≤ W)
    (h1 : W ≤ W1) : fchk k x y z W = false := by
  obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le h0
  obtain ⟨v, rfl⟩ := Nat.exists_eq_add_of_le h1
  rcases Nat.eq_zero_or_pos (u + v) with huv | huv
  · have hu : u = 0 := by omega
    have hv : v = 0 := by omega
    subst hu hv
    exact psound k x y z W0 x y z (W0+0+0) x y z (W0+0) 1 0 (by norm_num) (by ring) (by ring)
      (by ring) (by ring) h
  · exact psound k x y z W0 x y z (W0+u+v) x y z (W0+u) v u (by omega) (by ring) (by ring)
      (by ring) (by ring) h

def cov : ℕ → List (ℕ × ℕ × ℕ × ℕ × ℕ) → ℕ → Bool
  | S, [], hi => Nat.blt hi S
  | S, p :: L, hi => Nat.beq (p.1 + p.2.1 + p.2.2.1 + p.2.2.2.1) S &&
      cov (p.1 + p.2.1 + p.2.2.1 + p.2.2.2.2 + 1) L hi

lemma cov_ok (L : List (ℕ × ℕ × ℕ × ℕ × ℕ)) : ∀ S hi, cov S L hi = true → ∀ T, S ≤ T → T ≤ hi →
    ∃ p ∈ L, p.1 + p.2.1 + p.2.2.1 + p.2.2.2.1 ≤ T ∧ T ≤ p.1 + p.2.1 + p.2.2.1 + p.2.2.2.2 := by
  induction L with
  | nil =>
    intro S hi h T h1 h2
    simp only [cov, Nat.blt_eq] at h
    omega
  | cons p L ih =>
    intro S hi h T h1 h2
    simp only [cov, Bool.and_eq_true] at h
    have he := Nat.eq_of_beq_eq_true h.1
    by_cases hT : T ≤ p.1 + p.2.1 + p.2.2.1 + p.2.2.2.2
    · exact ⟨p, List.mem_cons_self .., by omega, hT⟩
    · obtain ⟨q, hq, hq1, hq2⟩ := ih _ hi h.2 T (by omega) h2
      exact ⟨q, List.mem_cons_of_mem _ hq, hq1, hq2⟩

lemma bq_ok {a b : ℕ} (h : Nat.beq a b = false) : (a == b) = false :=
  beq_eq_false_iff_ne.mpr (Nat.ne_of_beq_eq_false h)

lemma cm_ok {a b : ℕ} {r R : Bool} (h : (bif Nat.ble a b then r else false) = false)
    (ih : r = false → R = false) : (decide (a ≤ b) && R) = false := by
  cases hab : Nat.ble a b
  · have h1 : ¬ a ≤ b := fun e => by rw [Nat.ble_eq_true_of_le e] at hab; cases hab
    rw [decide_eq_false h1, Bool.false_and]
  · rw [hab] at h
    simp only [cond_true] at h
    rw [ih h, Bool.and_false]

theorem csound (k : ℕ) : ∀ (x y z w : ℕ), cchk k x y z w = false → fchk k x y z w = false := by
  induction k with
  | zero =>
    intro x y z w hp
    rw [cchk_zero] at hp
    rw [fchk_zero]
    simp only [Bool.or_eq_false_iff, and_assoc] at hp ⊢
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := hp
    exact ⟨bq_ok h1, bq_ok h2, bq_ok h3, bq_ok h4, bq_ok h5, bq_ok h6, bq_ok h7, bq_ok h8,
      bq_ok h9, bq_ok h10⟩
  | succ k ih =>
    intro x y z w hp
    rw [cchk_succ] at hp
    rw [fchk_succ]
    simp only [Bool.or_eq_false_iff, and_assoc] at hp ⊢
    obtain ⟨h1, h2, h3, h4, m01, m02, m03, m10, m12, m13, m20, m21, m23, m30, m31, m32⟩ := hp
    exact ⟨bq_ok h1, bq_ok h2, bq_ok h3, bq_ok h4,
      cm_ok m01 (ih (2*x) (y-x) z w),
      cm_ok m02 (ih (2*x) y (z-x) w),
      cm_ok m03 (ih (2*x) y z (w-x)),
      cm_ok m10 (ih (x-y) (2*y) z w),
      cm_ok m12 (ih x (2*y) (z-y) w),
      cm_ok m13 (ih x (2*y) z (w-y)),
      cm_ok m20 (ih (x-z) y (2*z) w),
      cm_ok m21 (ih x (y-z) (2*z) w),
      cm_ok m23 (ih x y (2*z) (w-z)),
      cm_ok m30 (ih (x-w) y z (2*w)),
      cm_ok m31 (ih x (y-w) z (2*w)),
      cm_ok m32 (ih x y (z-w) (2*w))⟩

def pgood (k : ℕ) (p : ℕ × ℕ × ℕ × ℕ × ℕ) : Bool :=
  bif Nat.beq p.2.2.2.1 p.2.2.2.2 then !cchk k p.1 p.2.1 p.2.2.1 p.2.2.2.1
  else !pchk k p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.1 p.2.1 p.2.2.1 p.2.2.2.2

lemma pgood_ok (k : ℕ) (p : ℕ × ℕ × ℕ × ℕ × ℕ) (h : pgood k p = true) (W : ℕ)
    (h0 : p.2.2.2.1 ≤ W) (h1 : W ≤ p.2.2.2.2) : fchk k p.1 p.2.1 p.2.2.1 W = false := by
  unfold pgood at h
  cases he : Nat.beq p.2.2.2.1 p.2.2.2.2
  · rw [he] at h
    simp only [cond_false, Bool.not_eq_true'] at h
    exact piece_ok k _ _ _ _ _ W h h0 h1
  · rw [he] at h
    simp only [cond_true, Bool.not_eq_true'] at h
    have hq := Nat.eq_of_beq_eq_true he
    have hW : W = p.2.2.2.1 := by omega
    rw [hW]
    exact csound k _ _ _ _ h

def allbad (k : ℕ) : List (ℕ × ℕ × ℕ × ℕ × ℕ) → Bool
  | [] => true
  | p :: L => pgood k p && allbad k L

lemma allbad_ok (k : ℕ) (L : List (ℕ × ℕ × ℕ × ℕ × ℕ)) (h : allbad k L = true) :
    ∀ p ∈ L, pgood k p = true := by
  induction L with
  | nil => intro p hp; cases hp
  | cons q L ih =>
    simp only [allbad, Bool.and_eq_true] at h
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · exact h.1
    · exact ih h.2 p hp

lemma near_ok (k lo hi : ℕ) (L : List (ℕ × ℕ × ℕ × ℕ × ℕ)) (hc : cov lo L hi = true)
    (hb : ∀ p ∈ L, pgood k p = true)
    (S : ℕ) (h1 : lo ≤ S) (h2 : S ≤ hi) :
    ∃ x y z W, x + y + z + W = S ∧ fchk k x y z W = false := by
  obtain ⟨p, hp, hp1, hp2⟩ := cov_ok L lo hi hc S h1 h2
  refine ⟨p.1, p.2.1, p.2.2.1, S - (p.1 + p.2.1 + p.2.2.1), by omega, ?_⟩
  exact pgood_ok k p (hb p hp) _ (by omega) (by omega)

lemma bstate (d w x y z : ℕ) (cert : fchk d w x y z = false) :
    ¬ canEmptyWithin (d+1) ![w,x,y,z] := by
  intro h
  have yes := (OMA.PouringTail.fast_iff d _).mpr h
  exact Bool.false_ne_true (cert.symm.trans yes)
lemma nd (k x y z W S : ℕ) (hS : x + y + z + W = S) (h : fchk k x y z W = false) :
    ¬ diameterAtMost S (k+1) := by
  intro hall
  apply bstate k x y z W h
  apply hall
  rw [OMA.R_oeis_a383586_R1.total_eq]
  exact hS

def L3_0 : List (ℕ × ℕ × ℕ × ℕ × ℕ) := [
  (3, 4, 14, 19, 19),
  (1, 8, 13, 19, 19),
  (5, 9, 11, 17, 17),
  (1, 9, 13, 20, 20),
  (1, 9, 14, 20, 21),
  (3, 4, 14, 25, 25),
  (2, 5, 16, 24, 24),
  (1, 8, 13, 26, 28),
  (2, 5, 16, 28, 29),
  (3, 4, 14, 32, 32),
  (1, 8, 13, 32, 33),
  (3, 4, 14, 35, 37),
  (2, 5, 16, 36, 41),
  (1, 9, 13, 42, 47),
  (3, 4, 14, 50, 97),
  (1, 8, 13, 97, 147)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bL3_0 : allbad 2 L3_0 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cov3 : cov 40 (L3_0) 168 = true := by decide +kernel

lemma bad3 : ∀ p ∈ (L3_0), pgood 2 p = true := by
  intro p hp
  exact allbad_ok 2 L3_0 bL3_0 p hp

lemma near3 (S : ℕ) (h1 : 40 ≤ S) (h2 : S ≤ 168) : ¬ diameterAtMost S 3 := by
  obtain ⟨x, y, z, W, hS, hf⟩ := near_ok 2 40 168 _ cov3 bad3 S h1 h2
  exact nd 2 x y z W S hS hf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma far3 (S : ℕ) (hS : 168 < S) : ¬ diameterAtMost S 3 := by
  apply OMA.PouringTail.reservoir_tail 3 4 14 3 _ S (by norm_num; omega)
  exact bstate 2 3 4 14 148 (by decide +kernel)

def L5_0 : List (ℕ × ℕ × ℕ × ℕ × ℕ) := [
  (3, 41, 55, 106, 106),
  (5, 13, 71, 117, 117),
  (13, 23, 27, 144, 144),
  (22, 39, 46, 101, 101),
  (7, 31, 37, 134, 134),
  (9, 34, 67, 100, 100),
  (19, 29, 41, 122, 122),
  (1, 35, 57, 119, 119),
  (5, 29, 47, 132, 132),
  (4, 9, 74, 127, 127),
  (7, 31, 37, 140, 140),
  (7, 31, 37, 141, 141),
  (8, 18, 55, 136, 136),
  (5, 29, 47, 137, 137),
  (11, 23, 37, 148, 148),
  (1, 37, 58, 124, 124),
  (13, 23, 27, 158, 158),
  (5, 16, 72, 129, 129),
  (7, 31, 37, 148, 148),
  (11, 23, 37, 153, 153),
  (13, 23, 27, 162, 162),
  (5, 13, 71, 137, 137),
  (17, 25, 37, 148, 148),
  (5, 29, 47, 147, 147),
  (5, 21, 59, 144, 144),
  (13, 23, 27, 167, 167),
  (8, 9, 68, 146, 146),
  (13, 22, 38, 159, 159),
  (11, 23, 37, 162, 162),
  (13, 23, 27, 171, 171),
  (8, 18, 55, 154, 154),
  (13, 22, 38, 163, 163),
  (7, 31, 37, 162, 162),
  (5, 29, 47, 157, 157),
  (7, 31, 37, 164, 164),
  (2, 19, 66, 153, 153),
  (11, 23, 37, 170, 170),
  (5, 37, 41, 159, 159),
  (13, 23, 27, 180, 181),
  (11, 23, 37, 174, 174),
  (14, 27, 38, 167, 167),
  (13, 23, 27, 184, 184),
  (8, 9, 68, 163, 163),
  (13, 23, 27, 186, 186),
  (13, 22, 38, 177, 177),
  (7, 31, 37, 176, 176),
  (11, 23, 37, 181, 181),
  (13, 23, 27, 190, 191),
  (11, 23, 37, 184, 184),
  (13, 23, 27, 193, 193),
  (13, 23, 27, 194, 194),
  (13, 22, 38, 185, 186),
  (13, 23, 27, 197, 197),
  (3, 35, 43, 180, 180),
  (13, 22, 38, 189, 189),
  (11, 23, 37, 192, 192),
  (6, 32, 43, 183, 184),
  (13, 23, 27, 203, 203),
  (17, 25, 37, 188, 191),
  (13, 23, 27, 208, 208),
  (13, 22, 38, 199, 199),
  (14, 27, 38, 194, 194),
  (13, 23, 27, 211, 211),
  (14, 23, 40, 198, 199),
  (13, 23, 27, 214, 214),
  (11, 23, 37, 207, 208),
  (13, 23, 27, 217, 217),
  (17, 25, 37, 202, 202),
  (11, 23, 37, 211, 211),
  (13, 23, 27, 220, 221),
  (11, 23, 37, 214, 217),
  (13, 23, 27, 226, 227),
  (11, 23, 37, 220, 222),
  (13, 22, 38, 221, 221),
  (13, 23, 27, 232, 234),
  (11, 23, 37, 227, 232),
  (13, 23, 27, 241, 241),
  (14, 23, 40, 228, 232),
  (13, 23, 27, 247, 253),
  (11, 23, 37, 246, 246),
  (13, 23, 27, 255, 257),
  (11, 23, 37, 250, 251),
  (13, 23, 27, 260, 260),
  (11, 23, 37, 253, 253),
  (13, 23, 27, 262, 263),
  (17, 25, 37, 248, 248),
  (13, 23, 27, 265, 282),
  (11, 23, 37, 275, 279),
  (13, 23, 27, 288, 293),
  (11, 23, 37, 286, 288),
  (13, 23, 27, 297, 305),
  (11, 23, 37, 298, 304),
  (7, 31, 37, 301, 314),
  (13, 23, 27, 327, 331),
  (8, 9, 68, 310, 356),
  (4, 9, 74, 355, 399),
  (11, 23, 37, 416, 477),
  (13, 23, 27, 486, 689),
  (5, 37, 41, 670, 1109),
  (13, 23, 27, 1130, 1954)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bL5_0 : allbad 4 L5_0 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cov5 : cov 205 (L5_0) 2016 = true := by decide +kernel

lemma bad5 : ∀ p ∈ (L5_0), pgood 4 p = true := by
  intro p hp
  exact allbad_ok 4 L5_0 bL5_0 p hp

lemma near5 (S : ℕ) (h1 : 205 ≤ S) (h2 : S ≤ 2016) : ¬ diameterAtMost S 5 := by
  obtain ⟨x, y, z, W, hS, hf⟩ := near_ok 4 205 2016 _ cov5 bad5 S h1 h2
  exact nd 4 x y z W S hS hf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma far5 (S : ℕ) (hS : 2016 < S) : ¬ diameterAtMost S 5 := by
  apply OMA.PouringTail.reservoir_tail 13 23 27 5 _ S (by norm_num; omega)
  exact bstate 4 13 23 27 1954 (by decide +kernel)

def L6_0 : List (ℕ × ℕ × ℕ × ℕ × ℕ) := [
  (5, 32, 144, 292, 292),
  (4, 19, 151, 300, 300),
  (7, 67, 89, 312, 312),
  (11, 139, 145, 181, 181),
  (23, 62, 97, 295, 295),
  (4, 19, 151, 304, 304),
  (8, 17, 148, 306, 306),
  (2, 35, 160, 283, 283),
  (3, 73, 95, 310, 310),
  (2, 33, 160, 287, 287),
  (32, 60, 73, 318, 318),
  (41, 67, 79, 297, 297),
  (37, 41, 79, 328, 328),
  (27, 46, 53, 360, 360),
  (4, 78, 89, 316, 316),
  (2, 35, 160, 291, 291),
  (13, 21, 103, 352, 352),
  (9, 49, 115, 317, 317),
  (4, 78, 89, 320, 320),
  (2, 73, 155, 262, 262),
  (8, 58, 97, 330, 330),
  (37, 41, 79, 337, 337),
  (27, 46, 53, 369, 369),
  (4, 17, 181, 294, 294),
  (13, 21, 103, 360, 360)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bL6_0 : allbad 5 L6_0 = true := by decide +kernel

def L6_1 : List (ℕ × ℕ × ℕ × ℕ × ℕ) := [
  (9, 17, 166, 306, 306),
  (8, 34, 153, 304, 304),
  (10, 71, 94, 325, 325),
  (31, 54, 82, 334, 334),
  (11, 39, 125, 327, 327),
  (3, 67, 83, 350, 350),
  (1, 75, 187, 241, 241),
  (3, 73, 95, 334, 334),
  (7, 71, 101, 327, 327),
  (13, 21, 103, 370, 370),
  (1, 84, 151, 272, 272),
  (8, 17, 148, 336, 336),
  (13, 21, 103, 373, 373),
  (32, 60, 73, 346, 346),
  (9, 17, 166, 320, 320),
  (3, 73, 95, 342, 342),
  (31, 65, 69, 349, 349),
  (13, 21, 103, 378, 378),
  (16, 79, 86, 335, 335),
  (8, 11, 164, 334, 334),
  (13, 21, 103, 381, 381),
  (27, 46, 53, 393, 393),
  (10, 49, 106, 355, 355),
  (27, 46, 53, 395, 395),
  (37, 41, 79, 365, 365)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bL6_1 : allbad 5 L6_1 = true := by decide +kernel

def L6_2 : List (ℕ × ℕ × ℕ × ℕ × ℕ) := [
  (13, 21, 103, 386, 386),
  (33, 37, 79, 375, 375),
  (8, 58, 97, 362, 362),
  (37, 41, 79, 369, 369),
  (11, 67, 81, 368, 368),
  (13, 21, 103, 391, 391),
  (32, 44, 79, 374, 374),
  (4, 78, 89, 359, 359),
  (13, 21, 103, 394, 394),
  (2, 39, 138, 353, 353),
  (27, 46, 53, 407, 407),
  (4, 78, 89, 363, 363),
  (33, 37, 79, 386, 386),
  (13, 21, 103, 399, 399),
  (27, 58, 68, 384, 384),
  (11, 19, 164, 344, 344),
  (41, 47, 75, 376, 376),
  (27, 46, 53, 414, 415),
  (29, 71, 89, 353, 353),
  (1, 69, 109, 364, 364),
  (5, 89, 107, 343, 343),
  (37, 41, 79, 388, 388),
  (8, 11, 172, 355, 355),
  (8, 17, 148, 374, 374),
  (27, 46, 53, 422, 422)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bL6_2 : allbad 5 L6_2 = true := by decide +kernel

def L6_3 : List (ℕ × ℕ × ℕ × ℕ × ℕ) := [
  (13, 21, 103, 412, 412),
  (17, 37, 143, 353, 353),
  (41, 47, 75, 388, 388),
  (8, 11, 172, 361, 361),
  (32, 44, 79, 398, 398),
  (5, 41, 119, 389, 389),
  (27, 61, 65, 402, 402),
  (13, 21, 103, 419, 420),
  (27, 46, 53, 432, 433),
  (13, 21, 103, 423, 423),
  (33, 37, 79, 412, 412),
  (13, 21, 103, 425, 425),
  (43, 49, 59, 412, 412),
  (8, 11, 164, 381, 381),
  (32, 44, 79, 410, 410),
  (13, 21, 103, 429, 430),
  (47, 59, 79, 383, 383),
  (13, 21, 103, 432, 432),
  (5, 41, 119, 405, 405),
  (13, 21, 103, 434, 434),
  (31, 54, 82, 405, 405),
  (32, 44, 79, 418, 418),
  (13, 21, 103, 437, 437),
  (13, 21, 103, 438, 438),
  (23, 55, 93, 405, 405)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bL6_3 : allbad 5 L6_3 = true := by decide +kernel

def L6_4 : List (ℕ × ℕ × ℕ × ℕ × ℕ) := [
  (11, 35, 137, 394, 394),
  (27, 61, 65, 425, 425),
  (10, 49, 106, 414, 414),
  (41, 47, 75, 417, 417),
  (27, 58, 68, 428, 428),
  (13, 21, 103, 445, 445),
  (13, 21, 103, 446, 446),
  (13, 21, 103, 447, 447),
  (27, 46, 53, 459, 459),
  (27, 46, 53, 460, 461),
  (13, 21, 103, 451, 451),
  (32, 52, 75, 430, 430),
  (27, 46, 53, 464, 464),
  (27, 58, 68, 438, 438),
  (47, 59, 79, 407, 407),
  (27, 46, 53, 467, 467),
  (33, 37, 79, 445, 445),
  (27, 46, 53, 469, 469),
  (13, 21, 103, 459, 459),
  (13, 21, 103, 460, 460),
  (27, 46, 53, 472, 472),
  (13, 21, 103, 462, 462),
  (27, 46, 53, 474, 475),
  (32, 44, 79, 447, 447),
  (13, 21, 103, 466, 466)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bL6_4 : allbad 5 L6_4 = true := by decide +kernel

def L6_5 : List (ℕ × ℕ × ℕ × ℕ × ℕ) := [
  (27, 46, 53, 478, 478),
  (32, 44, 79, 450, 450),
  (8, 58, 97, 443, 443),
  (13, 21, 103, 470, 470),
  (13, 62, 102, 431, 431),
  (13, 21, 103, 472, 472),
  (27, 61, 65, 457, 457),
  (27, 46, 53, 485, 486),
  (27, 46, 53, 487, 487),
  (33, 37, 79, 465, 465),
  (27, 62, 82, 444, 444),
  (13, 21, 103, 479, 479),
  (27, 46, 53, 491, 496),
  (32, 52, 75, 464, 464),
  (9, 49, 115, 451, 451),
  (27, 46, 53, 499, 499),
  (43, 49, 59, 475, 475),
  (33, 37, 79, 478, 478),
  (27, 46, 53, 502, 503),
  (8, 58, 97, 467, 467),
  (13, 21, 103, 494, 494),
  (41, 47, 75, 469, 469),
  (33, 37, 79, 484, 484),
  (27, 58, 68, 481, 481),
  (7, 67, 89, 472, 472)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bL6_5 : allbad 5 L6_5 = true := by decide +kernel

def L6_6 : List (ℕ × ℕ × ℕ × ℕ × ℕ) := [
  (13, 21, 103, 499, 499),
  (33, 37, 79, 488, 488),
  (13, 21, 103, 501, 503),
  (27, 61, 65, 488, 488),
  (13, 21, 103, 505, 505),
  (33, 37, 79, 494, 494),
  (27, 46, 53, 518, 521),
  (13, 21, 103, 511, 513),
  (33, 37, 79, 502, 502),
  (27, 46, 53, 526, 526),
  (13, 21, 103, 516, 517),
  (27, 46, 53, 529, 530),
  (32, 52, 75, 498, 498),
  (32, 44, 79, 503, 503),
  (13, 21, 103, 522, 524),
  (7, 67, 89, 499, 499),
  (13, 21, 103, 526, 526),
  (27, 46, 53, 538, 539),
  (27, 46, 53, 540, 541),
  (27, 61, 65, 515, 515),
  (32, 44, 79, 514, 514),
  (27, 46, 53, 544, 545),
  (43, 49, 59, 521, 521),
  (27, 46, 53, 547, 548),
  (13, 21, 103, 538, 538)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bL6_6 : allbad 5 L6_6 = true := by decide +kernel

def L6_7 : List (ℕ × ℕ × ℕ × ℕ × ℕ) := [
  (27, 46, 53, 550, 550),
  (27, 61, 65, 524, 524),
  (41, 47, 75, 515, 515),
  (13, 21, 103, 542, 543),
  (13, 21, 103, 544, 544),
  (27, 61, 65, 529, 529),
  (27, 46, 53, 557, 557),
  (43, 49, 59, 533, 534),
  (10, 49, 106, 521, 521),
  (27, 46, 53, 561, 562),
  (17, 67, 71, 534, 534),
  (32, 44, 79, 535, 535),
  (43, 49, 59, 540, 540),
  (13, 21, 103, 555, 555),
  (27, 46, 53, 567, 567),
  (13, 21, 103, 557, 558),
  (43, 49, 59, 545, 545),
  (27, 46, 53, 571, 572),
  (13, 21, 103, 562, 564),
  (43, 49, 59, 551, 551),
  (27, 46, 53, 577, 580),
  (33, 37, 79, 558, 558),
  (27, 46, 53, 582, 582),
  (13, 21, 103, 572, 572),
  (41, 47, 75, 547, 547)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bL6_7 : allbad 5 L6_7 = true := by decide +kernel

def L6_8 : List (ℕ × ℕ × ℕ × ℕ × ℕ) := [
  (27, 46, 53, 585, 586),
  (13, 21, 103, 576, 576),
  (17, 67, 71, 559, 559),
  (43, 49, 59, 564, 564),
  (13, 21, 103, 579, 579),
  (27, 46, 53, 591, 591),
  (13, 21, 103, 581, 581),
  (27, 46, 53, 593, 594),
  (13, 21, 103, 584, 585),
  (27, 46, 53, 597, 598),
  (33, 37, 79, 576, 576),
  (27, 46, 53, 600, 600),
  (13, 21, 103, 590, 590),
  (27, 58, 68, 575, 578),
  (33, 37, 79, 583, 583),
  (27, 46, 53, 607, 608),
  (13, 21, 103, 598, 599),
  (27, 46, 53, 611, 611),
  (33, 37, 79, 589, 589),
  (27, 46, 53, 613, 614),
  (33, 37, 79, 592, 592),
  (13, 21, 103, 605, 606),
  (33, 37, 79, 595, 596),
  (41, 47, 75, 583, 584),
  (13, 21, 103, 611, 611)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bL6_8 : allbad 5 L6_8 = true := by decide +kernel

def L6_9 : List (ℕ × ℕ × ℕ × ℕ × ℕ) := [
  (27, 61, 65, 596, 596),
  (17, 67, 71, 595, 595),
  (13, 21, 103, 614, 614),
  (27, 46, 53, 626, 627),
  (27, 58, 68, 601, 601),
  (27, 46, 53, 629, 629),
  (17, 67, 71, 601, 608),
  (27, 46, 53, 638, 639),
  (27, 61, 65, 613, 614),
  (27, 46, 53, 642, 643),
  (13, 21, 103, 633, 634),
  (27, 46, 53, 646, 646),
  (13, 21, 103, 636, 636),
  (27, 46, 53, 648, 649),
  (43, 49, 59, 625, 625),
  (33, 37, 79, 628, 629),
  (13, 21, 103, 642, 642),
  (27, 46, 53, 654, 656),
  (13, 21, 103, 646, 648),
  (33, 37, 79, 637, 637),
  (27, 46, 53, 661, 661),
  (33, 37, 79, 639, 643),
  (27, 46, 53, 667, 667),
  (13, 21, 103, 657, 657),
  (27, 46, 53, 669, 669)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bL6_9 : allbad 5 L6_9 = true := by decide +kernel

def L6_10 : List (ℕ × ℕ × ℕ × ℕ × ℕ) := [
  (13, 21, 103, 659, 660),
  (33, 37, 79, 649, 651),
  (27, 46, 53, 675, 676),
  (43, 49, 59, 652, 652),
  (33, 37, 79, 655, 655),
  (13, 21, 103, 668, 668),
  (27, 46, 53, 680, 680),
  (33, 37, 79, 658, 659),
  (27, 46, 53, 683, 683),
  (33, 37, 79, 661, 661),
  (43, 49, 59, 660, 660),
  (27, 46, 53, 686, 689),
  (27, 61, 65, 663, 664),
  (27, 46, 53, 692, 692),
  (33, 37, 79, 670, 670),
  (27, 46, 53, 694, 696),
  (33, 37, 79, 674, 678),
  (27, 46, 53, 702, 702),
  (33, 37, 79, 680, 680),
  (27, 46, 53, 704, 706),
  (33, 37, 79, 684, 684),
  (27, 46, 53, 708, 710),
  (33, 37, 79, 688, 688),
  (27, 46, 53, 712, 713),
  (33, 37, 79, 691, 694)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bL6_10 : allbad 5 L6_10 = true := by decide +kernel

def L6_11 : List (ℕ × ℕ × ℕ × ℕ × ℕ) := [
  (27, 46, 53, 718, 721),
  (13, 21, 103, 711, 711),
  (33, 37, 79, 700, 700),
  (27, 58, 68, 697, 700),
  (27, 61, 65, 701, 705),
  (27, 46, 53, 733, 734),
  (33, 37, 79, 712, 712),
  (27, 46, 53, 736, 737),
  (33, 37, 79, 715, 715),
  (33, 37, 79, 716, 717),
  (13, 21, 103, 730, 731),
  (13, 21, 103, 732, 732),
  (33, 37, 79, 721, 722),
  (27, 46, 53, 746, 748),
  (43, 49, 59, 724, 728),
  (13, 21, 103, 743, 744),
  (43, 49, 59, 731, 734),
  (13, 21, 103, 749, 749),
  (32, 44, 79, 732, 736),
  (33, 37, 79, 743, 750),
  (37, 41, 79, 743, 749),
  (27, 46, 53, 781, 781),
  (27, 46, 53, 782, 782),
  (13, 21, 103, 772, 772),
  (33, 37, 79, 761, 763)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bL6_11 : allbad 5 L6_11 = true := by decide +kernel

def L6_12 : List (ℕ × ℕ × ℕ × ℕ × ℕ) := [
  (27, 46, 53, 787, 787),
  (13, 21, 103, 777, 779),
  (33, 37, 79, 768, 774),
  (27, 46, 53, 798, 801),
  (13, 21, 103, 791, 792),
  (33, 37, 79, 781, 783),
  (27, 46, 53, 807, 808),
  (13, 21, 103, 798, 798),
  (33, 37, 79, 787, 791),
  (13, 21, 103, 804, 804),
  (27, 46, 53, 816, 817),
  (13, 21, 103, 807, 811),
  (17, 67, 71, 794, 806),
  (13, 21, 103, 825, 825),
  (33, 37, 79, 814, 815),
  (27, 46, 53, 839, 840),
  (13, 21, 103, 830, 838),
  (27, 46, 53, 850, 855),
  (13, 21, 103, 845, 846),
  (27, 46, 53, 858, 862),
  (13, 21, 103, 852, 867),
  (27, 46, 53, 879, 879),
  (13, 21, 103, 869, 869),
  (27, 46, 53, 881, 882),
  (13, 21, 103, 872, 874)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bL6_12 : allbad 5 L6_12 = true := by decide +kernel

def L6_13 : List (ℕ × ℕ × ℕ × ℕ × ℕ) := [
  (27, 46, 53, 886, 886),
  (13, 21, 103, 876, 904),
  (13, 21, 103, 905, 935),
  (27, 46, 53, 947, 952),
  (13, 21, 103, 942, 959),
  (27, 46, 53, 971, 974),
  (13, 21, 103, 964, 973),
  (27, 46, 53, 985, 1020),
  (13, 21, 103, 1010, 1016),
  (27, 46, 53, 1028, 1054),
  (13, 21, 103, 1044, 1103),
  (27, 46, 53, 1115, 1190),
  (17, 67, 71, 1162, 1194),
  (27, 61, 65, 1197, 1240),
  (27, 61, 65, 1241, 1321),
  (27, 61, 65, 1322, 1424),
  (33, 37, 79, 1429, 1606),
  (13, 21, 103, 1619, 2094),
  (27, 61, 65, 2079, 3781),
  (27, 46, 53, 3809, 7939)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bL6_13 : allbad 5 L6_13 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cov6 : cov 473 (L6_0 ++ L6_1 ++ L6_2 ++ L6_3 ++ L6_4 ++ L6_5 ++ L6_6 ++ L6_7 ++ L6_8 ++ L6_9 ++ L6_10 ++ L6_11 ++ L6_12 ++ L6_13) 8064 = true := by decide +kernel

lemma bad6 : ∀ p ∈ (L6_0 ++ L6_1 ++ L6_2 ++ L6_3 ++ L6_4 ++ L6_5 ++ L6_6 ++ L6_7 ++ L6_8 ++ L6_9 ++ L6_10 ++ L6_11 ++ L6_12 ++ L6_13), pgood 5 p = true := by
  intro p hp
  simp only [List.mem_append] at hp
  rcases hp with (((((((((((((h0 | h1) | h2) | h3) | h4) | h5) | h6) | h7) | h8) | h9) | h10) | h11) | h12) | h13)
  · exact allbad_ok 5 L6_0 bL6_0 p h0
  · exact allbad_ok 5 L6_1 bL6_1 p h1
  · exact allbad_ok 5 L6_2 bL6_2 p h2
  · exact allbad_ok 5 L6_3 bL6_3 p h3
  · exact allbad_ok 5 L6_4 bL6_4 p h4
  · exact allbad_ok 5 L6_5 bL6_5 p h5
  · exact allbad_ok 5 L6_6 bL6_6 p h6
  · exact allbad_ok 5 L6_7 bL6_7 p h7
  · exact allbad_ok 5 L6_8 bL6_8 p h8
  · exact allbad_ok 5 L6_9 bL6_9 p h9
  · exact allbad_ok 5 L6_10 bL6_10 p h10
  · exact allbad_ok 5 L6_11 bL6_11 p h11
  · exact allbad_ok 5 L6_12 bL6_12 p h12
  · exact allbad_ok 5 L6_13 bL6_13 p h13

lemma near6 (S : ℕ) (h1 : 473 ≤ S) (h2 : S ≤ 8064) : ¬ diameterAtMost S 6 := by
  obtain ⟨x, y, z, W, hS, hf⟩ := near_ok 5 473 8064 _ cov6 bad6 S h1 h2
  exact nd 5 x y z W S hS hf

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma far6 (S : ℕ) (hS : 8064 < S) : ¬ diameterAtMost S 6 := by
  apply OMA.PouringTail.reservoir_tail 27 46 53 6 _ S (by norm_num; omega)
  exact bstate 5 27 46 53 7939 (by decide +kernel)

end OMA.A383586T

open OMA.S_oeis_a383586 in
theorem OMA.solution : OMA.R_oeis_a383586_R1_H2_R1.H1 := by
  intro S
  refine ⟨fun h hd => ?_, fun h hd => ?_, fun h hd => ?_⟩
  · by_cases hs : S ≤ 168
    · exact OMA.A383586T.near3 S (by omega) hs hd.1
    · exact OMA.A383586T.far3 S (by omega) hd.1
  · by_cases hs : S ≤ 2016
    · exact OMA.A383586T.near5 S (by omega) hs hd.1
    · exact OMA.A383586T.far5 S (by omega) hd.1
  · by_cases hs : S ≤ 8064
    · exact OMA.A383586T.near6 S (by omega) hs hd.1
    · exact OMA.A383586T.far6 S (by omega) hd.1
