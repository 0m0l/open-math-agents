import OMAReductions.R_oeis_a091508_R2

-- Credit: @minimumnz
/- A necessary condition for avoiding the diagonal forever. Times here are
one-based, so the state at time t is b n (t-1). On an escaping tail:
* At times 2 mod 4, any excess above 3t strictly decreases until zero.
* Eventually all gcds belong to {1,2,3}. The dynamics then use divisibility
  by 2 and 3 alone, and no update can share a divisor 4, 5, or 6.
* At every sufficiently late time t = 14 mod 36 the state x satisfies
  t < x ≤ 7t/6 and is 1, 2 or 4 mod 6.

The table in wheel records upper bounds for 6x/t indexed by x modulo 6.
A bound at most 6 rules out the state. For an update with gcd d and
output y, gcd(t+1,d*y)=d even when d=1. Taking gcd with gcd(36,6*d)
turns this into a small test on just the time and output residues.
All table transitions are verified by the kernel via transit. -/

namespace OMA.R_oeis_a091508_R2_H2_R1
open OMA.S_oeis_a091508
lemma advance (n t : ℕ) (ht : 1 ≤ t) :
    b n t = if Nat.gcd (t+1) (b n (t-1)) = 1 then b n (t-1) + (t+1)
      else b n (t-1) / Nat.gcd (t+1) (b n (t-1)) := by
  cases t with
  | zero => omega
  | succ t => rfl

lemma basic (n t : ℕ) (ht : 1 ≤ t) (h : t-1+1 < b n (t-1)) :
    (Nat.gcd (t+1) (b n (t-1)) = 1 ∧ b n t = b n (t-1) + (t+1)) ∨
    (2 ≤ Nat.gcd (t+1) (b n (t-1)) ∧
       b n (t-1) = Nat.gcd (t+1) (b n (t-1)) * b n t) := by
  rw [advance n t ht]
  split_ifs with d
  · exact Or.inl ⟨d,rfl⟩
  · have := Nat.gcd_pos_of_pos_left (b n (t-1)) (show 0 < t+1 by omega)
    exact Or.inr ⟨by omega,(Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)).symm⟩

lemma rough (n t : ℕ) (ht : 1 ≤ t) (h : t < b n (t-1)) :
    b n t ≤ b n (t-1) + (t+1) ∧
    (b n t = b n (t-1) + (t+1) ∨ 2 * b n t ≤ b n (t-1)) := by
  rcases basic n t ht (by omega) with u|u
  · exact ⟨u.2.le,Or.inl u.2⟩
  have hh := (Nat.mul_le_mul_right (b n t) u.1).trans u.2.ge
  exact ⟨by omega, Or.inr hh⟩

lemma decrease_four (n t : ℕ) (ht : 2 ≤ t) (r : t%4=2)
    (h : ∀ i ≥ t, i < b n (i-1)) :
    b n (t+4-1) ≤ 3*(t+4) ∨
      b n (t+4-1)-3*(t+4) < b n (t-1)-3*t := by
  have h0 := h t le_rfl
  have h1 := h (t+1) (by omega)
  have h2 := h (t+2) (by omega)
  have h3 := h (t+3) (by omega)
  have h4 := h (t+4) (by omega)
  simp only [Nat.add_sub_cancel] at h1
  have e1 := (rough n t (by omega) h0).1
  have e2 := (rough n (t+1) (by omega) h1).1
  have e3 := (rough n (t+2) (by omega) h2).1
  have e4 := (rough n (t+3) (by omega) h3).1
  change b n (t+1) ≤ b n t + (t+2) at e2
  change b n (t+2) ≤ b n (t+1) + (t+3) at e3
  change b n (t+3) ≤ b n (t+2) + (t+4) at e4
  have even_dvd (k : ℕ) (hk : 1 ≤ k) (hp : k < b n (k-1)) (he : 2 ∣ k+1)
      (hu : 2 ∣ b n (k-1)) : 2 * b n k ≤ b n (k-1) := by
    have hg := Nat.dvd_gcd he hu
    rcases basic n k hk (by omega) with u|u
    · omega
    exact (Nat.mul_le_mul_right _ u.1).trans u.2.ge
  by_cases p : 2 ∣ b n (t+1)
  · have d : 4 ∣ Nat.gcd (t+2) (b n t) := by
      have hm := Nat.gcd_dvd_left (t+2) (b n t)
      rcases basic n (t+1) (by omega) h1 with u|u
      · change Nat.gcd (t+2) (b n t) = 1 ∧ b n (t+1) = b n t + (t+2) at u
        have := Nat.dvd_gcd (by omega : 2 ∣ t+2) (by omega : 2 ∣ b n t)
        omega
      change 2 ≤ Nat.gcd (t+2) (b n t) ∧ b n t = Nat.gcd (t+2) (b n t) * b n (t+1) at u
      by_cases hq : 4 ∣ b n t
      · exact Nat.dvd_gcd (by omega) hq
      have hq' := Nat.dvd_gcd (by omega : 2 ∣ t+2) ((dvd_mul_of_dvd_right p _).trans u.2.symm.dvd)
      have h4' := Nat.mul_dvd_mul hq' p
      exact (hq (by rw [u.2];exact h4')).elim
    rcases basic n (t+1) (by omega) h1 with u|u
    · change Nat.gcd (t+2) (b n t) = 1 ∧ _ at u
      omega
    change 2 ≤ Nat.gcd (t+2) (b n t) ∧ b n t = Nat.gcd (t+2) (b n t) * b n (t+1) at u
    have hd := (Nat.mul_le_mul_right (b n (t+1)) (show 4 ≤ Nat.gcd (t+2) (b n t) by omega)).trans u.2.ge
    change b n (t+3) ≤ _ ∨ b n (t+3)-_ < _
    omega
  by_cases q : 2 ∣ b n (t+2)
  · have hd := even_dvd (t+3) (by omega) h3 (by omega) q
    change 2 * b n (t+3) ≤ b n (t+2) at hd
    change b n (t+3) ≤ _ ∨ b n (t+3)-_ < _
    omega
  have hx := (rough n (t+2) (by omega) h2).2
  change b n (t+2) = b n (t+1)+(t+3) ∨ 2*b n (t+2) ≤ b n (t+1) at hx
  have hodd : ¬ 2 ∣ Nat.gcd (t+3) (b n (t+1)) :=
    fun d => p (d.trans (Nat.gcd_dvd_right _ _))
  rcases basic n (t+2) (by omega) (by omega) with u|u
  · change _ ∧ b n (t+2) = b n (t+1)+(t+3) at u
    omega
  change 2 ≤ Nat.gcd (t+3) (b n (t+1)) ∧
    b n (t+1) = Nat.gcd (t+3) (b n (t+1)) * b n (t+2) at u
  have hd := (Nat.mul_le_mul_right (b n (t+2))
    (show 3 ≤ Nat.gcd (t+3) (b n (t+1)) by omega)).trans u.2.ge
  change b n (t+3) ≤ _ ∨ b n (t+3)-_ < _
  omega


lemma coarse (n t : ℕ) (ht : 2 ≤ t) (r : t%4=2)
    (h : ∀ i ≥ t, i < b n (i-1)) :
    ∃ k ≥ t, k%4=2 ∧ b n (k-1) ≤ 3*k := by
  obtain ⟨d,eq⟩ := (show ∃ d, b n (t-1)-3*t = d from ⟨_,rfl⟩)
  induction d using Nat.strong_induction_on generalizing t with
  | h d ih =>
    rcases decrease_four n t ht r h with l|l
    · exact ⟨t+4,by omega,by omega,l⟩
    obtain ⟨k,w,u,v⟩ := ih _ (l.trans_eq eq) (t+4) (by omega) (by omega)
      (fun i hi => h i (by omega)) rfl
    exact ⟨k,by omega,u,v⟩

lemma align (n t : ℕ) (ht : 2 ≤ t) (r : t%4=2) (h : ∀ i ≥ t, i < b n (i-1)) :
    ∃ k ≥ t, k%36 = 34 ∧ b n (k-1) ≤ 3*k := by
  obtain ⟨u,ut,ru,hu⟩ := coarse n t ht r h
  have all (l : ℕ) : b n (u+4*l-1) ≤ 3*(u+4*l) := by
    induction l with
    | zero => simpa using hu
    | succ l ih =>
      rw [Nat.mul_succ,← add_assoc]
      exact (decrease_four n (u+4*l) (by omega) (by omega) (fun i hi => h i (by omega))).resolve_right (by omega)
  refine ⟨u+4*(8-u%36/4),by omega,?_,all _⟩
  omega

lemma residue {k y d : ℕ} (e : d = Nat.gcd k (d*y)) :
    let z := Nat.gcd 36 (6*d)
    Nat.gcd d z = Nat.gcd (k%36) (Nat.gcd (d*(y%6)) z) := by
  let z := Nat.gcd 36 (6*d)
  have q : d*y ≡ d*(y%6) [MOD z] := by
    apply Nat.ModEq.of_dvd (Nat.gcd_dvd_right 36 (6*d))
    rw [mul_comm 6 d]
    exact (show y ≡ y%6 [MOD 6] by simp [Nat.ModEq]).mul_left' d
  have s : k ≡ k%36 [MOD Nat.gcd (d*(y%6)) z] :=
    Nat.ModEq.of_dvd ((Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_left _ _))
      (show k ≡ k%36 [MOD 36] by simp [Nat.ModEq])
  calc Nat.gcd d z = Nat.gcd (Nat.gcd k (d*y)) z := congrArg (fun a => Nat.gcd a z) e
       _ = _ := by rw [Nat.gcd_assoc,q.gcd_eq,s.gcd_eq]

lemma transit {n t r : ℕ} (ht : 1 ≤ t) (hr : (t+1)%36=r)
    (h : ∀ i ≥ t, i < b n (i-1))
    (U V : List ℕ)
    (hu : 6 * b n (t-1) ≤ U[(b n (t-1))%6]! * t)
    (cap : ∀ x : Fin 6, U[x.val]! ≤ 36)
    (cert : ∀ j : Fin 6, ∀ i : Fin 7, 0 < i.val →
      let d := i.val
      let z := Nat.gcd 36 (6*d)
      let w := U[(if d=1 then j.val+36-r else d*j.val)%6]!
      Nat.gcd d z = Nat.gcd r (Nat.gcd (d*j.val) z) →
      6 < w → w + (if d=1 then 6 else 0) ≤ d * V[j.val]! ∧ (6*d < w → d ≤ 3)) :
    6 * b n t ≤ V[(b n t)%6]! * (t+1) ∧ Nat.gcd (t+1) (b n (t-1)) ≤ 3 := by
  let x := b n (t-1)
  let y := b n t
  let d := Nat.gcd (t+1) x
  have px : t < x := h t le_rfl
  have py : t+1 < y := h (t+1) (by omega)
  have ud : U[x%6]! ≤ 36 := cap ⟨_,Nat.mod_lt _ (by decide)⟩
  have ub : 6*x ≤ U[x%6]! * t := hu
  have xl : x ≤ 6*t := by nlinarith
  have ul : 6 < U[x%6]! := by nlinarith
  have H : (d = 1 ∧ y = x + (t+1)) ∨ (2 ≤ d ∧ x = d*y) := basic n t ht (by omega)
  have dl : 0 < d := by omega
  have dh : d < 7 := by
    rcases H with u|u
    · omega
    nlinarith [u.2]
  have e : d = Nat.gcd (t+1) (d*y) := by
    rcases H with u|u
    · rw [u.1,one_mul,u.2,Nat.gcd_add_self_right]
      exact u.1.symm
    rw [← u.2]
  have es := residue e
  dsimp only at es
  rw [hr] at es
  have cl := cert ⟨y%6,Nat.mod_lt _ (by decide)⟩ ⟨d,dh⟩ dl es
  have ex : (if d=1 then y%6+36-r else d*(y%6))%6 = x%6 := by
    rcases H with u|u
    · rw [if_pos u.1];omega
    rw [if_neg (show d ≠ 1 by omega),u.2,Nat.mul_mod d y,Nat.mul_mod d (y%6),Nat.mod_mod]
  dsimp only at cl
  rw [ex] at cl
  obtain ⟨cl,h3⟩ := cl ul
  refine ⟨?_,?_⟩
  swap
  ·
    rcases H with u|u
    · change d ≤ 3
      omega
    apply h3
    by_contra! hv
    have hle := ub.trans (Nat.mul_le_mul_right t hv)
    rw [u.2] at hle
    nlinarith [Nat.mul_lt_mul_of_pos_left (show t < y by omega) dl]
  change 6 * y ≤ V[y%6]! * (t+1)
  rcases H with u|u
  · rw [if_pos u.1,u.1,one_mul] at cl
    nlinarith [u.2]
  rw [if_neg (show d ≠ 1 by omega),add_zero] at cl
  apply Nat.le_of_mul_le_mul_left _ dl
  calc d*(6*y) = 6*x := by rw [u.2];ring
       _ ≤ _ := ub
       _ ≤ (d*V[y%6]!)*(t+1) := Nat.mul_le_mul cl (by omega)
       _ = _ := by ring


set_option maxHeartbeats 5000000 in
lemma wheel (n t : ℕ) (ht : 2 ≤ t) (r : t%36=34) (h : ∀ i ≥ t, i < b n (i-1))
    (start : b n (t-1) ≤ 3*t) :
    b n (t+36-1) ≤ 3*(t+36) ∧ 6*b n (t+16-1) ≤ 7*(t+16) ∧
    ∀ i < 36, Nat.gcd (t+i+1) (b n (t+i-1)) ≤ 3 := by
  have h0 : 6*b n (t-1) ≤ ([18,18,18,18,18,18] : List ℕ)[b n (t-1)%6]! * t := by
    have z : ∀ i : Fin 6, ([18,18,18,18,18,18] : List ℕ)[i.val]! = 18 := by decide +kernel
    rw [z ⟨_,Nat.mod_lt _ (by decide)⟩]
    omega
  obtain ⟨h1,d0⟩ := transit (n := n) (t := t+0) (r := 35)
    (by omega) (by omega) (fun _ hi => h _ (by omega)) [18,18,18,18,18,18] [24,24,24,24,24,24]
    h0 (by decide +kernel) (by decide +kernel)
  obtain ⟨h2,d1⟩ := transit (n := n) (t := t+1) (r := 0)
    (by omega) (by omega) (fun _ hi => h _ (by omega)) [24,24,24,24,24,24] [0,30,6,3,6,30]
    h1 (by decide +kernel) (by decide +kernel)
  obtain ⟨h3,d2⟩ := transit (n := n) (t := t+2) (r := 1)
    (by omega) (by omega) (fun _ hi => h _ (by omega)) [0,30,6,3,6,30] [36,6,36,0,0,6]
    h2 (by decide +kernel) (by decide +kernel)
  obtain ⟨h4,d3⟩ := transit (n := n) (t := t+3) (r := 2)
    (by omega) (by omega) (fun _ hi => h _ (by omega)) [36,6,36,0,0,6] [18,18,4,18,18,4]
    h3 (by decide +kernel) (by decide +kernel)
  obtain ⟨h5,d4⟩ := transit (n := n) (t := t+4) (r := 3)
    (by omega) (by omega) (fun _ hi => h _ (by omega)) [18,18,4,18,18,4] [6,24,6,6,24,6]
    h4 (by decide +kernel) (by decide +kernel)
  obtain ⟨h6,d5⟩ := transit (n := n) (t := t+5) (r := 4)
    (by omega) (by omega) (fun _ hi => h _ (by omega)) [6,24,6,6,24,6] [0,6,3,0,6,30]
    h5 (by decide +kernel) (by decide +kernel)
  obtain ⟨h7,d6⟩ := transit (n := n) (t := t+6) (r := 5)
    (by omega) (by omega) (fun _ hi => h _ (by omega)) [0,6,3,0,6,30] [0,6,0,0,36,5]
    h6 (by decide +kernel) (by decide +kernel)
  obtain ⟨h8,d7⟩ := transit (n := n) (t := t+7) (r := 6)
    (by omega) (by omega) (fun _ hi => h _ (by omega)) [0,6,0,0,36,5] [0,4,18,0,4,18]
    h7 (by decide +kernel) (by decide +kernel)
  obtain ⟨h9,d8⟩ := transit (n := n) (t := t+8) (r := 7)
    (by omega) (by omega) (fun _ hi => h _ (by omega)) [0,4,18,0,4,18] [24,4,3,24,4,3]
    h8 (by decide +kernel) (by decide +kernel)
  obtain ⟨h10,d9⟩ := transit (n := n) (t := t+9) (r := 8)
    (by omega) (by omega) (fun _ hi => h _ (by omega)) [24,4,3,24,4,3] [6,0,0,12,0,30]
    h9 (by decide +kernel) (by decide +kernel)
  obtain ⟨h11,d10⟩ := transit (n := n) (t := t+10) (r := 9)
    (by omega) (by omega) (fun _ hi => h _ (by omega)) [6,0,0,12,0,30] [0,6,36,2,0,5]
    h10 (by decide +kernel) (by decide +kernel)
  obtain ⟨h12,d11⟩ := transit (n := n) (t := t+11) (r := 10)
    (by omega) (by omega) (fun _ hi => h _ (by omega)) [0,6,36,2,0,5] [0,18,4,0,18,4]
    h11 (by decide +kernel) (by decide +kernel)
  obtain ⟨h13,d12⟩ := transit (n := n) (t := t+12) (r := 11)
    (by omega) (by omega) (fun _ hi => h _ (by omega)) [0,18,4,0,18,4] [24,3,4,24,3,4]
    h12 (by decide +kernel) (by decide +kernel)
  obtain ⟨h14,d13⟩ := transit (n := n) (t := t+13) (r := 12)
    (by omega) (by omega) (fun _ hi => h _ (by omega)) [24,3,4,24,3,4] [2,8,2,8,2,8]
    h13 (by decide +kernel) (by decide +kernel)
  obtain ⟨h15,d14⟩ := transit (n := n) (t := t+14) (r := 13)
    (by omega) (by omega) (fun _ hi => h _ (by omega)) [2,8,2,8,2,8] [14,2,14,2,14,2]
    h14 (by decide +kernel) (by decide +kernel)
  obtain ⟨h16,d15⟩ := transit (n := n) (t := t+15) (r := 14)
    (by omega) (by omega) (fun _ hi => h _ (by omega)) [14,2,14,2,14,2] [7,7,7,7,7,7]
    h15 (by decide +kernel) (by decide +kernel)
  obtain ⟨h17,d16⟩ := transit (n := n) (t := t+16) (r := 15)
    (by omega) (by omega) (fun _ hi => h _ (by omega)) [7,7,7,7,7,7] [3,13,13,3,13,13]
    h16 (by decide +kernel) (by decide +kernel)
  obtain ⟨h18,d17⟩ := transit (n := n) (t := t+17) (r := 16)
    (by omega) (by omega) (fun _ hi => h _ (by omega)) [3,13,13,3,13,13] [0,7,4,19,4,19]
    h17 (by decide +kernel) (by decide +kernel)
  obtain ⟨h19,d18⟩ := transit (n := n) (t := t+18) (r := 17)
    (by omega) (by omega) (fun _ hi => h _ (by omega)) [0,7,4,19,4,19] [13,4,25,4,25,3]
    h18 (by decide +kernel) (by decide +kernel)
  obtain ⟨h20,d19⟩ := transit (n := n) (t := t+19) (r := 18)
    (by omega) (by omega) (fun _ hi => h _ (by omega)) [13,4,25,4,25,3] [0,13,13,0,13,13]
    h19 (by decide +kernel) (by decide +kernel)
  obtain ⟨h21,d20⟩ := transit (n := n) (t := t+20) (r := 19)
    (by omega) (by omega) (fun _ hi => h _ (by omega)) [0,13,13,0,13,13] [19,3,19,19,3,19]
    h20 (by decide +kernel) (by decide +kernel)
  obtain ⟨h22,d21⟩ := transit (n := n) (t := t+21) (r := 20)
    (by omega) (by omega) (fun _ hi => h _ (by omega)) [19,3,19,19,3,19] [5,25,5,10,3,25]
    h21 (by decide +kernel) (by decide +kernel)
  obtain ⟨h23,d22⟩ := transit (n := n) (t := t+22) (r := 21)
    (by omega) (by omega) (fun _ hi => h _ (by omega)) [5,25,5,10,3,25] [0,5,31,4,31,5]
    h22 (by decide +kernel) (by decide +kernel)
  obtain ⟨h24,d23⟩ := transit (n := n) (t := t+23) (r := 22)
    (by omega) (by omega) (fun _ hi => h _ (by omega)) [0,5,31,4,31,5] [0,16,16,0,16,16]
    h23 (by decide +kernel) (by decide +kernel)
  obtain ⟨h25,d24⟩ := transit (n := n) (t := t+24) (r := 23)
    (by omega) (by omega) (fun _ hi => h _ (by omega)) [0,16,16,0,16,16] [22,22,4,22,22,4]
    h24 (by decide +kernel) (by decide +kernel)
  obtain ⟨h26,d25⟩ := transit (n := n) (t := t+25) (r := 24)
    (by omega) (by omega) (fun _ hi => h _ (by omega)) [22,22,4,22,22,4] [2,28,3,8,6,11]
    h25 (by decide +kernel) (by decide +kernel)
  obtain ⟨h27,d26⟩ := transit (n := n) (t := t+26) (r := 25)
    (by omega) (by omega) (fun _ hi => h _ (by omega)) [2,28,3,8,6,11] [17,4,34,2,14,6]
    h26 (by decide +kernel) (by decide +kernel)
  obtain ⟨h28,d27⟩ := transit (n := n) (t := t+27) (r := 26)
    (by omega) (by omega) (fun _ hi => h _ (by omega)) [17,4,34,2,14,6] [9,17,7,9,17,7]
    h27 (by decide +kernel) (by decide +kernel)
  obtain ⟨h29,d28⟩ := transit (n := n) (t := t+28) (r := 27)
    (by omega) (by omega) (fun _ hi => h _ (by omega)) [9,17,7,9,17,7] [1,23,13,1,23,13]
    h28 (by decide +kernel) (by decide +kernel)
  obtain ⟨h30,d29⟩ := transit (n := n) (t := t+29) (r := 28)
    (by omega) (by omega) (fun _ hi => h _ (by omega)) [1,23,13,1,23,13] [0,7,4,19,6,29]
    h29 (by decide +kernel) (by decide +kernel)
  obtain ⟨h31,d30⟩ := transit (n := n) (t := t+30) (r := 29)
    (by omega) (by omega) (fun _ hi => h _ (by omega)) [0,7,4,19,6,29] [13,6,25,4,35,5]
    h30 (by decide +kernel) (by decide +kernel)
  obtain ⟨h32,d31⟩ := transit (n := n) (t := t+31) (r := 30)
    (by omega) (by omega) (fun _ hi => h _ (by omega)) [13,6,25,4,35,5] [3,13,18,3,13,18]
    h31 (by decide +kernel) (by decide +kernel)
  obtain ⟨h33,d32⟩ := transit (n := n) (t := t+32) (r := 31)
    (by omega) (by omega) (fun _ hi => h _ (by omega)) [3,13,18,3,13,18] [24,4,19,24,4,19]
    h32 (by decide +kernel) (by decide +kernel)
  obtain ⟨h34,d33⟩ := transit (n := n) (t := t+33) (r := 32)
    (by omega) (by omega) (fun _ hi => h _ (by omega)) [24,4,19,24,4,19] [6,25,5,12,3,30]
    h33 (by decide +kernel) (by decide +kernel)
  obtain ⟨h35,d34⟩ := transit (n := n) (t := t+34) (r := 33)
    (by omega) (by omega) (fun _ hi => h _ (by omega)) [6,25,5,12,3,30] [0,6,36,4,31,5]
    h34 (by decide +kernel) (by decide +kernel)
  obtain ⟨h36,d35⟩ := transit (n := n) (t := t+35) (r := 34)
    (by omega) (by omega) (fun _ hi => h _ (by omega)) [0,6,36,4,31,5] [0,18,16,0,18,16]
    h35 (by decide +kernel) (by decide +kernel)
  refine ⟨?_,?_,?_⟩
  · have z : ∀ i : Fin 6, ([0,18,16,0,18,16] : List ℕ)[i.val]! ≤ 18 := by decide +kernel
    have e := h36.trans (Nat.mul_le_mul_right _ (z ⟨_,Nat.mod_lt _ (by decide)⟩))
    change b n (t+35) ≤ 3*(t+36)
    omega
  · have z : ∀ i : Fin 6, ([7,7,7,7,7,7] : List ℕ)[i.val]! ≤ 7 := by decide +kernel
    exact h16.trans (Nat.mul_le_mul_right _ (z ⟨_,Nat.mod_lt _ (by decide)⟩))
  intro i hi
  interval_cases i
  · exact d0
  · exact d1
  · exact d2
  · exact d3
  · exact d4
  · exact d5
  · exact d6
  · exact d7
  · exact d8
  · exact d9
  · exact d10
  · exact d11
  · exact d12
  · exact d13
  · exact d14
  · exact d15
  · exact d16
  · exact d17
  · exact d18
  · exact d19
  · exact d20
  · exact d21
  · exact d22
  · exact d23
  · exact d24
  · exact d25
  · exact d26
  · exact d27
  · exact d28
  · exact d29
  · exact d30
  · exact d31
  · exact d32
  · exact d33
  · exact d34
  · exact d35


lemma repeated (n t : ℕ) (ht : 2 ≤ t) (r : t%36=34) (h : ∀ i ≥ t, i < b n (i-1))
    (start : b n (t-1) ≤ 3*t) :
    (∀ i ≥ t, Nat.gcd (i+1) (b n (i-1)) ≤ 3) ∧
    (∀ i ≥ t, i%36=14 → 6*b n (i-1) ≤ 7*i) := by
  have recur (k : ℕ) : b n (t+36*k-1) ≤ 3*(t+36*k) := by
    induction k with
    | zero => simpa using start
    | succ k ih =>
      rw [Nat.mul_succ,← add_assoc]
      exact (wheel n (t+36*k) (by omega) (by omega) (fun i hi => h i (by omega)) ih).1
  have H (k : ℕ) := wheel n (t+36*k) (by omega) (by omega) (fun i hi => h i (by omega)) (recur k)
  constructor
  · intro i hi
    have eq : i=t+36*((i-t)/36)+(i-t)%36 := by omega
    exact eq.symm ▸ (H ((i-t)/36)).2.2 ((i-t)%36) (by omega)
  · intro i hi hmod
    have eq : i=t+36*((i-t)/36)+16 := by omega
    exact eq.symm ▸ (H ((i-t)/36)).2.1

lemma clipped (n i : ℕ) (hi : 1 ≤ i) (h : Nat.gcd (i+1) (b n (i-1)) ≤ 3) :
    b n i = (if 2 ∣ i+1 ∧ 2 ∣ b n (i-1) then b n (i-1)/2
             else if 3 ∣ i+1 ∧ 3 ∣ b n (i-1) then b n (i-1)/3 else b n (i-1)+i+1) ∧
    ∀ d : ℕ, 4 ≤ d → d ∣ i+1 → ¬ d ∣ b n (i-1) := by
  have a := Nat.gcd_dvd_left (i+1) (b n (i-1))
  have b' := Nat.gcd_dvd_right (i+1) (b n (i-1))
  have p := Nat.gcd_pos_of_pos_left (b n (i-1)) (show 0 < i+1 by omega)
  constructor
  · rw [advance _ _ hi]
    split_ifs with e u v u v
    all_goals
      try have dd := Nat.dvd_gcd u.1 u.2
      try have de := Nat.dvd_gcd v.1 v.2
      try omega
      try congr 1 <;> omega
    have deq : Nat.gcd (i+1) (b n (i-1)) = 2 ∨ Nat.gcd (i+1) (b n (i-1)) = 3 := by omega
    rcases deq with deq|deq <;> rw [deq] at a b' <;> omega
  intro d hd f g
  have := Nat.le_of_dvd p (Nat.dvd_gcd f g)
  omega

lemma modes (x : ℕ → ℕ) (t : ℕ) (r : t%36=14)
    (bnd : 6*x t ≤ 7*t) (high : ∀ i ≥ t, i < x i)
    (step : ∀ i ≥ t, x (i+1) =
      if 2 ∣ i+1 ∧ 2 ∣ x i then x i/2 else if 3 ∣ i+1 ∧ 3 ∣ x i then x i/3 else x i+i+1)
    (avoid : ∀ i ≥ t, ∀ d : ℕ, 4 ≤ d → d ∣ i+1 → ¬ d ∣ x i) :
    x t%6=1 ∨ x t%6=2 ∨ x t%6=4 := by
  have s := step t le_rfl
  have z := high (t+1) (by omega)
  have o : ¬ 2 ∣ t+1 := by omega
  have q : 3 ∣ t+1 := by omega
  simp only [o, q, false_and, true_and, if_false] at s
  split_ifs at s with hh
  · omega
  by_contra! m
  have e := step (t+1) (by omega)
  rw [if_pos (by constructor <;> omega)] at e
  have u := avoid (t+1) (by omega) 4 (by decide) (by omega)
  have v := step (t+2) (by omega)
  rw [if_neg (by omega),if_neg (by omega)] at v
  change x (t+2) = _ at e
  change x (t+3) = _ at v
  have w := avoid (t+3) (by omega) 6 (by decide) (by omega)
  omega

def H1 : Prop := ∀ (t : ℕ) (x : ℕ → ℕ), t%36 = 14 → x t%6 = 1 →
    (∀ i ≥ t, x (i+1) = if 2 ∣ i+1 ∧ 2 ∣ x i then x i/2
                          else if 3 ∣ i+1 ∧ 3 ∣ x i then x i/3 else x i+i+1) →
    (∀ i ≥ t, ∀ d ∈ ({4,5,6} : Finset ℕ), d ∣ i+1 → ¬ d ∣ x i) →
    (∀ i ≥ t, i%36 = 14 → 6*x i ≤ 7*i) → ∃ i ≥ t, x i ≤ i

def H2 : Prop := ∀ (t : ℕ) (x : ℕ → ℕ), t%36 = 14 → (x t%6 = 2 ∨ x t%6 = 4) →
    (∀ i ≥ t, x (i+1) = if 2 ∣ i+1 ∧ 2 ∣ x i then x i/2
                          else if 3 ∣ i+1 ∧ 3 ∣ x i then x i/3 else x i+i+1) →
    (∀ i ≥ t, ∀ d ∈ ({4,5,6} : Finset ℕ), d ∣ i+1 → ¬ d ∣ x i) →
    (∀ i ≥ t, i%36 = 14 → 6*x i ≤ 7*i) → ∃ i ≥ t, x i ≤ i

theorem main : H1 → H2 → OMA.R_oeis_a091508_R2.H2 := by
  intro h1 h2 n j _ _ _ _
  by_contra! h
  let x := fun i => b n (i-1)
  have high (i : ℕ) (hi : i ≥ j+2) : i < x i := by
    simpa [x, Nat.sub_add_cancel (show 1 ≤ i by omega)] using h (i-1) (by omega)
  obtain ⟨t,lt,r,s⟩ := align n (4*j+2) (by omega) (by omega) (fun i hi => high i (by omega))
  obtain ⟨g,w⟩ := repeated n t (by omega) r (fun i hi => high i (by omega)) s
  let u := t+16
  have ru : u%36=14 := by unfold u;omega
  have bnd (i : ℕ) (hi : i ≥ u) (ri : i%36=14) : 6*x i ≤ 7*i := w i (by unfold u at hi;omega) ri
  have hi (i : ℕ) (e : i ≥ u) := high i (by unfold u at e;omega)
  have step (i : ℕ) (e : i ≥ u) : x (i+1) = if 2 ∣ i+1 ∧ 2 ∣ x i then x i/2
      else if 3 ∣ i+1 ∧ 3 ∣ x i then x i/3 else x i+i+1 :=
    (clipped n i (by unfold u at e;omega) (g i (by unfold u at e;omega))).1
  have avoid (i : ℕ) (e : i ≥ u) := (clipped n i (by unfold u at e;omega)
    (g i (by unfold u at e;omega))).2
  have weak (i : ℕ) (e : i ≥ u) (d : ℕ) (hd : d ∈ ({4,5,6} : Finset ℕ)) :
      d ∣ i+1 → ¬ d ∣ x i := by
    apply avoid i e
    simp at hd
    omega
  have exit' : ∃ i ≥ u, x i ≤ i := by
    rcases modes x u ru (bnd _ le_rfl ru) hi step avoid with m|m
    · exact h1 u x ru m step weak bnd
    · exact h2 u x ru m step weak bnd
  obtain ⟨i,e,d⟩ := exit'
  exact (hi i e).not_ge d

end OMA.R_oeis_a091508_R2_H2_R1
