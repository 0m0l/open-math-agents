import OMAStatements.S_oeis_a045999
import Mathlib

/- For the binary Gleichniszahlen-Reihe of A045998–A045999 and the length question
   cited to Worrick, Lewis and Shrader (1999). Kontorovich's 2018 letter to Wolfram
   records the earlier Payne–Kontorovich pair rules and qualitative growth observations. -/
namespace OMA.S_oeis_a045999
open Polynomial
abbrev Q := Polynomial (ZMod 2)
noncomputable def evolve (s : ℕ × Q) : ℕ × Q :=
  let m := s.1
  let P := s.2
  (if P.coeff m = (m : ZMod 2) then m+1 else m,
    (1+X)*P - C (P.coeff m)*X^(m+1))

noncomputable def orbitHeight (t : ℕ) : ℕ := ((evolve^[t]) (1,1)).1

end OMA.S_oeis_a045999


namespace OMA.S_oeis_a045999
open Polynomial

private def bit (v : Bool) : ZMod 2 := if v then 1 else 0

/-- From right to left, run symbols alternate starting with d, and the bit
x records the complement of the run parity which follows its symbol. -/
private def pairs (d : Bool) : List Bool → List Bool
  | [] => []
  | x::xs => d::(!x)::pairs (!d) xs

private def lastBit (p : Bool) : List Bool → Bool
  | [] => p
  | x::xs => lastBit x xs

/-- The final count digit differs from its adjacent symbol. -/
private def extra (d x : Bool) : List Bool → Bool
  | [] => x==d
  | y::ys => extra (!d) y ys

private def updated (d p x : Bool) : List Bool → List Bool
  | [] => (x ^^ p)::(if x==d then [false] else [])
  | y::ys => (x ^^ p)::updated (!d) x y ys

private theorem local_read (d p x : Bool) (xs : List Bool) :
    scanRuns d (p==d) ((!x)::pairs (!d) xs) =
      pairs d (updated d p x xs) := by
  induction xs generalizing d p x with
  | nil => cases d <;> cases p <;> cases x <;> rfl
  | cons y ys ih =>
    have h := congrArg (fun l : List Bool => d :: (!(x ^^ p)) :: l) (ih (!d) x y)
    cases d <;> cases p <;> cases x <;> exact h

private theorem read_pairs (x : Bool) (xs : List Bool) :
    describe ((pairs true (x::xs)).reverse) =
      (pairs true (updated true true x xs)).reverse := by
  simp only [describe,List.reverse_reverse,pairs]
  exact congrArg List.reverse (local_read true true x xs)

private theorem pairs_len (d : Bool) (xs : List Bool) :
    (pairs d xs).length=2*xs.length := by
  induction xs generalizing d with
  | nil => rfl
  | cons x xs ih => simp [pairs,ih,Nat.mul_add]

private theorem upd_len (d p x : Bool) (xs : List Bool) :
    (updated d p x xs).length=(x::xs).length + (if extra d x xs then 1 else 0) := by
  induction xs generalizing d p x with
  | nil => cases x <;> cases d <;> rfl
  | cons y ys ih =>
    simp only [updated,extra,List.length_cons,ih,List.length_cons]
    split <;> rename_i hh <;> simp_all

private theorem extra_eq (d x : Bool) (xs : List Bool) :
    extra d x xs = true ↔ bit (lastBit x xs) = bit d + (xs.length : ℕ) := by
  induction xs generalizing d x with
  | nil => cases d <;> cases x <;> decide
  | cons y ys ih =>
    rw [extra,lastBit,ih,List.length_cons,Nat.cast_add_one]
    have hd : bit (!d)=bit d+1 := by cases d <;> decide
    rw [hd,add_right_comm,add_assoc]

private noncomputable def body : List Bool → Q
  | [] => 0
  | x::xs => C (bit x) + X*body xs

private noncomputable def state (xs : List Bool) : ℕ × Q :=
  (xs.length, 1+X*body xs)

private theorem xor_bit (x p : Bool) : bit (x ^^ p) = bit x + bit p := by
  cases x <;> cases p <;> decide

private theorem body_updated (d p x : Bool) (xs : List Bool) :
    body (updated d p x xs) = (1+X)*body (x::xs) + C (bit p) -
      C (bit (lastBit x xs))*X^((x::xs).length) := by
  induction xs generalizing d p x with
  | nil =>
    have eq : body (updated d p x []) = C (bit (x ^^ p)) := by
      cases d <;> cases x <;> simp [updated,body,bit]
    rw [eq,xor_bit,map_add]
    simp only [body,lastBit,mul_zero,add_zero,List.length_cons,List.length_nil]
    ring
  | cons y ys ih =>
    simp only [updated,body,xor_bit,map_add,ih,lastBit,List.length_cons,pow_succ]
    ring

private theorem body_top (x : Bool) (xs : List Bool) :
    (body (x::xs)).coeff xs.length = bit (lastBit x xs) := by
  induction xs generalizing x with
  | nil => simp [body,lastBit]
  | cons y ys ih =>
    rw [body,coeff_add,List.length_cons,coeff_C,if_neg (by omega),
      zero_add,coeff_X_mul,ih,lastBit]

private theorem state_top (x : Bool) (xs : List Bool) :
    ((state (x::xs)).2).coeff ((x::xs).length) = bit (lastBit x xs) := by
  change (1+X*body (x::xs)).coeff (xs.length+1) = _
  rw [coeff_add,coeff_one,if_neg (by omega),zero_add,coeff_X_mul,body_top]

private theorem state_step (x : Bool) (xs : List Bool) :
    state (updated true true x xs) = evolve (state (x::xs)) := by
  have top := state_top x xs
  have par : extra true x xs = true ↔
      ((state (x::xs)).2).coeff ((x::xs).length) = ((x::xs).length : ℕ) := by
    rw [top]
    simpa only [show bit true = 1 from rfl,List.length_cons,Nat.cast_add_one,add_comm] using extra_eq true x xs
  apply Prod.ext
  · change (updated true true x xs).length = if _ then _ else _
    rw [upd_len]
    change _ = if ((state (x::xs)).2).coeff ((x::xs).length) = ((x::xs).length : ℕ)
      then (x::xs).length+1 else (x::xs).length
    by_cases he : extra true x xs = true
    · rw [if_pos he,if_pos (par.mp he)]
    · rw [if_neg he,if_neg (mt par.mpr he),Nat.add_zero]
  · change 1+X*body (updated true true x xs) = (1+X)*(1+X*body (x::xs)) -
        C (((state (x::xs)).2).coeff ((x::xs).length))*X^((x::xs).length+1)
    rw [top,body_updated,pow_succ]
    rw [show bit true = 1 from rfl,map_one]
    ring

private theorem word_orbit (t : ℕ) : ∃ (x : Bool) (xs : List Bool),
    word (t+1) = (pairs true (x::xs)).reverse ∧
    state (x::xs) = (evolve^[t]) (1,1) := by
  induction t with
  | zero =>
    refine ⟨false,[],rfl,?_⟩
    simp [state,body,bit]
  | succ t ih =>
    obtain ⟨x,xs,hw,hs⟩ := ih
    have hstep := state_step x xs
    rw [hs] at hstep
    have hw' : word (t+1+1) = (pairs true (updated true true x xs)).reverse := by
      rw [word,hw,read_pairs]
    rw [Function.iterate_succ_apply'] 
    have pos := upd_len true true x xs
    cases e : updated true true x xs with
    | nil => rw [e] at pos; simp only [List.length_nil,List.length_cons] at pos; omega
    | cons y ys => exact ⟨y,ys,by simpa only [e] using hw',by simpa only [e] using hstep⟩

theorem length_orbit (t : ℕ) : (word (t+1)).length=2*orbitHeight t := by
  obtain ⟨x,xs,hw,hs⟩ := word_orbit t
  change _ = 2*((evolve^[t]) (1,1)).1
  rw [← hs,hw,List.length_reverse,pairs_len]
  rfl

theorem orbit_pos (t : ℕ) : 0 < orbitHeight t := by
  obtain ⟨x,xs,hw,hs⟩ := word_orbit t
  change 0 < ((evolve^[t]) (1,1)).1
  rw [←hs]
  exact Nat.succ_pos _

end OMA.S_oeis_a045999



namespace OMA.S_oeis_a045999
open Polynomial
noncomputable abbrev Z : Q := 1+X
noncomputable abbrev D : Q := 1+X^2+X^4

theorem Z_degree : Z.natDegree=1 := by
  unfold Z
  rw [add_comm]
  simpa using (natDegree_X_add_C (1:ZMod 2))

theorem D_degree : D.natDegree=4 := by
  apply (natDegree_add_eq_right_of_natDegree_lt ?_).trans (natDegree_X_pow 4)
  apply lt_of_le_of_lt (natDegree_add_le ..)
  simp

theorem D_ne : D ≠ 0 := by
  intro h
  have := D_degree
  simp [h] at this

theorem Z_ne : Z ≠ 0 := by
  intro h
  have := Z_degree
  simp [h] at this

theorem char_frob (a : ℕ) : Z^(2^a) = 1 + X^(2^a) := by
  simpa [Z] using (add_pow_char_pow (1:Q) X 2 a)

theorem Z_four : Z^4 = 1 + X^4 := char_frob 2

theorem D_erase (m u : ℕ) (P : Q)
    (h : D*P = Z^u+X^(m+1)*Z^3) :
    D*(Z*P-X^(m+1)) = Z^(u+1)+X^(m+3) := by
  have aux : Z^4 - D = (X:Q)^2 := by
    rw [Z_four]
    change 1+X^4 - (1+X^2+X^4) = (X:Q)^2
    rw [show 1+X^4-(1+X^2+X^4) = -(X:Q)^2 by ring, CharTwo.neg_eq]
  calc
    _ = Z*(D*P)-D*X^(m+1) := by ring
    _ = Z^(u+1) + X^(m+1)*(Z^4-D) := by rw [h,pow_succ]; ring
    _ = _ := by rw [aux,←pow_add]

theorem generic_degree (m u : ℕ) (R : Q) (hu : u+1 < m+3)
    (h : D*R = Z^(u+1) + X^(m+3)) : R ≠ 0 ∧ R.natDegree+4=m+3 := by
  have hd : (D*R).natDegree=m+3 := by
    rw [h,natDegree_add_eq_right_of_natDegree_lt,natDegree_X_pow]
    simpa [natDegree_pow,Z_degree] using hu
  have ne : R ≠ 0 := by intro hz; simp [hz] at hd
  rw [natDegree_mul D_ne ne,D_degree] at hd
  exact ⟨ne,by omega⟩

theorem generic_next (m u : ℕ) (R : Q) (h : D*R = Z^(u+1)+X^(m+3)) :
    D*(Z^3*R) = Z^(u+4)+X^(m+3)*Z^3 := by
  calc
    _ = Z^3*(D*R) := by ring
    _ = _ := by rw [h, mul_add,←pow_add]; congr 1 <;> ring

theorem special_poly (a : ℕ) :
    let b := 2^a
    Z^(3*b)+(X:Q)^(3*b) = 1+X^b+X^(2*b) := by
  dsimp only
  rw [Nat.mul_comm 3, pow_mul, pow_mul, char_frob,
    Nat.mul_comm 2 (2^a), pow_mul]
  generalize (X:Q)^(2^a) = Y
  rw [show (1+Y)^3 = (1+Y)^2*(1+Y) by ring,CharTwo.add_sq,one_pow]
  linear_combination (CharTwo.add_self_eq_zero (Y^3))

theorem special_next (a m : ℕ) (R : Q) (hm : m+3=3*2^a)
    (h : D*R=1+X^(2^a)+X^(2*2^a)) :
    D*(Z^(2^a+3)*R) = Z^3+X^(m+3)*Z^3 := by
  rw [show D*(Z^(2^a+3)*R) = Z^3*(Z^(2^a)*(D*R)) by rw [pow_add]; ring,
    h,char_frob,hm,Nat.mul_comm 3,Nat.mul_comm 2 (2^a), pow_mul,pow_mul]
  generalize (X:Q)^(2^a)=Y
  have cancel : (1+Y)*(1+Y+Y^2)=1+Y^3 := by
    linear_combination (CharTwo.add_self_eq_zero Y) + (CharTwo.add_self_eq_zero (Y^2))
  rw [cancel]; ring

end OMA.S_oeis_a045999


namespace OMA.S_oeis_a045999
open Polynomial
theorem coeff_at_degree (P : Q) (h : P ≠ 0) : P.coeff P.natDegree=1 := by
  have n : P.coeff P.natDegree ≠ 0 := by simpa only [coeff_natDegree] using (leadingCoeff_ne_zero.mpr h)
  exact (by decide : ∀ a : ZMod 2, a ≠ 0 → a = 1) _ n

theorem evolve_wall (m : ℕ) (P : Q) (h : Odd m) (ne : P ≠ 0)
    (hd : P.natDegree=m) :
    evolve (m,P)=(m+1,Z*P-X^(m+1)) := by
  have c : P.coeff m=1 := hd ▸ coeff_at_degree P ne
  simp [evolve,c,h.natCast_zmod_two,Z]

theorem evolve_below_even (m : ℕ) (P : Q) (h : Even m) (hd : P.natDegree < m) :
    evolve (m,P)=(m+1,Z*P) := by
  simp [evolve,coeff_eq_zero_of_natDegree_lt hd,h.natCast_zmod_two,Z]

theorem evolve_below_odd (m : ℕ) (P : Q) (h : Odd m) (hd : P.natDegree < m) :
    evolve (m,P)=(m,Z*P) := by
  simp [evolve,coeff_eq_zero_of_natDegree_lt hd,h.natCast_zmod_two,Z]

theorem advance_below (m j : ℕ) (P : Q) (h : Odd m) (ne : P ≠ 0) (bound : P.natDegree+j ≤ m) :
    evolve^[j] (m,P)=(m,Z^j*P) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply',ih (by omega),evolve_below_odd m _ h]
    · rw [pow_succ]; ring_nf
    · rw [natDegree_mul (pow_ne_zero _ Z_ne) ne,natDegree_pow,Z_degree]; omega

/-- From an odd maximum the next even height lasts one step.
At the following odd height, multiplication by 1+X proceeds until its degree reaches the height. -/
theorem advance_after_erase (m : ℕ) (R : Q) (hm : Odd m) (ne : R ≠ 0)
    (hd : R.natDegree < m+1) (j : ℕ) (hj : R.natDegree+j+1 ≤ m+2) :
    evolve^[j+1] (m+1,R)=(m+2,Z^(j+1)*R) := by
  have he : Even (m+1) := by simpa using hm.add_odd (by decide : Odd 1)
  have ho : Odd (m+2) := hm.add_even (by decide)
  rw [Function.iterate_succ_apply,evolve_below_even _ _ he hd,
    advance_below _ _ _ ho (mul_ne_zero Z_ne ne)]
  · rw [pow_succ,mul_assoc]
  · rw [natDegree_mul Z_ne ne,Z_degree]; omega
end OMA.S_oeis_a045999

namespace OMA.S_oeis_a045999
open Polynomial

structure Wall (m u : ℕ) where
  time : ℕ
  P : Q
  state : evolve^[time] (1,1)=(m,P)
  odd : Odd m
  ne : P ≠ 0
  deg : P.natDegree=m
  inv : D*P=Z^u+X^(m+1)*Z^3

def Block (m len : ℕ) := ∃ start : ℕ, ∀ t : ℕ,
  orbitHeight t=m ↔ start≤t ∧ t < start+len

theorem height_mono : Monotone orbitHeight := by
  apply monotone_nat_of_le_succ
  intro t
  simp only [orbitHeight,Function.iterate_succ_apply']
  generalize evolve^[t] (1,1)=s
  rcases s with ⟨m,p⟩
  simp only [evolve]; split <;> simp

theorem bounds_block (b k d : ℕ)
    (lo : orbitHeight b < k) (first : orbitHeight (b+1)=k)
    (last : orbitHeight (b+d)=k) (hi : k < orbitHeight (b+d+1)) :
    Block k d := by
  refine ⟨b+1,?_⟩
  intro t
  constructor
  · intro e
    by_cases h : t≤b
    · have := height_mono h; omega
    by_cases h' : b+d+1≤t
    · have := height_mono h'; omega
    omega
  · rintro ⟨h,h'⟩
    have h₁ := height_mono h
    have h₂ := height_mono (by omega : t≤b+d)
    omega

theorem wall_time {m u : ℕ} (w : Wall m u) :
    orbitHeight w.time=m ∧ orbitHeight (w.time+1)=m+1 := by
  simp [orbitHeight,Function.iterate_succ_apply',w.state,evolve_wall m _ w.odd w.ne w.deg]

theorem next_wall {m u u' k : ℕ} (w : Wall m u) (hk : 0<k)
    (R : Q) (erase : R=Z*w.P-X^(m+1)) (ne : R ≠ 0)
    (room : R.natDegree < m+1) (degree : R.natDegree+k=m+2)
    (inv : D*(Z^k*R) = Z^u'+X^(m+3)*Z^3) :
    Nonempty (Wall (m+2) u') ∧ Block (m+1) 1 ∧ Block (m+2) k := by
  have hstep : evolve^[w.time+1] (1,1)=(m+1,R) := by
    rw [Function.iterate_succ_apply',w.state,evolve_wall _ _ w.odd w.ne w.deg,erase]
  have hrun (j : ℕ) (hj : j+1 ≤ k) :
      evolve^[w.time+1+(j+1)] (1,1)=(m+2,Z^(j+1)*R) := by
    rw [Nat.add_comm (w.time+1),Function.iterate_add_apply,hstep]
    apply advance_after_erase _ _ w.odd ne room
    omega
  have hfinal : evolve^[w.time+1+k] (1,1)=(m+2,Z^k*R) := by
    obtain ⟨j,rfl⟩ : ∃ j,k=j+1 := ⟨k-1,by omega⟩
    exact hrun j le_rfl
  let w' : Wall (m+2) u' := ⟨w.time+1+k,_,hfinal,w.odd.add_even (by decide),
    mul_ne_zero (pow_ne_zero _ Z_ne) ne,by rw [natDegree_mul (pow_ne_zero _ Z_ne) ne,natDegree_pow,Z_degree]; omega,
    by simpa [Nat.add_assoc] using inv⟩
  have a := wall_time w
  have b := wall_time w'
  have beginOdd : orbitHeight (w.time+1+1)=m+2 := congrArg Prod.fst (hrun 0 (by omega))
  change orbitHeight (w.time+1+k)=m+2 ∧ orbitHeight (w.time+1+k+1)=m+2+1 at b
  exact ⟨⟨w'⟩,bounds_block w.time (m+1) 1 (by omega) a.2 a.2 (by omega),
    bounds_block (w.time+1) (m+2) k (by omega) beginOdd b.1 (by omega)⟩

end OMA.S_oeis_a045999

namespace OMA.S_oeis_a045999
open Polynomial

theorem ordinary {m u : ℕ} (w : Wall m u) (hu : u+1 < m+3) :
    Nonempty (Wall (m+2) (u+4)) ∧ Block (m+1) 1 ∧ Block (m+2) 3 := by
  let R := Z*w.P-X^(m+1)
  have h := D_erase m u w.P w.inv
  have ⟨ne,deg⟩ := generic_degree m u R hu h
  exact next_wall w (by decide : 0<3) R rfl ne (by omega) (by omega) (generic_next m u R h)

theorem extraordinary {m u : ℕ} (w : Wall m u) (a : ℕ) (_ha : 0<a)
    (hm : m+3=3*2^a) (hu : u+1=3*2^a) :
    Nonempty (Wall (m+2) 3) ∧ Block (m+1) 1 ∧ Block (m+2) (2^a+3) := by
  let R := Z*w.P-X^(m+1)
  have h : D*R=1+X^(2^a)+X^(2*2^a) := by
    rw [show D*R=Z^(u+1)+X^(m+3) from D_erase m u w.P w.inv,hu,hm]
    exact special_poly a
  have pos : 0 < 2^a := by positivity
  have hd : (D*R).natDegree=2*2^a := by
    rw [h,natDegree_add_eq_right_of_natDegree_lt,natDegree_X_pow]
    apply lt_of_le_of_lt (natDegree_add_le ..)
    simp only [natDegree_one,natDegree_X_pow,zero_le, max_eq_right]; omega
  have ne : R ≠ 0 := by intro hz; simp [hz] at hd
  rw [natDegree_mul D_ne ne,D_degree] at hd
  exact next_wall w (by omega : 0<2^a+3) R rfl ne (by omega) (by omega)
    (special_next a m R hm h)

theorem origin_step : evolve (1,1)=(1,Z) := by simp [evolve,Z,coeff_one]
theorem first_wall : Nonempty (Wall 1 1) := by
  refine ⟨⟨1,Z,by simpa using origin_step,by decide,Z_ne,Z_degree,?_⟩⟩
  change D*Z=Z^1+X^2*Z^3
  have zsq : Z^2=1+X^2 := char_frob 1
  rw [pow_one,show Z^3=Z^2*Z by ring,zsq]
  unfold D
  ring
theorem first_block : Block 1 2 := by
  have z : orbitHeight 0 = 1 := rfl
  have o : orbitHeight 1 = 1 := congrArg Prod.fst origin_step
  have t : orbitHeight 2 = 2 := by
    change (evolve (evolve (1,1))).1=2
    rw [origin_step, evolve_wall 1 Z (by decide) Z_ne Z_degree]
  refine ⟨0,fun n => ?_⟩
  by_cases h : n<2
  · interval_cases n <;> simp [z,o]
  · have he := height_mono (show 2≤n by omega)
    omega
end OMA.S_oeis_a045999

namespace OMA.S_oeis_a045999

private theorem duration_regular (m a : ℕ) (ho : Odd m) (hm : 1 < m)
    (lo : 3*2^a < 2*(m+1)) (hi : m+1 < 3*2^a) : duration m=3 := by
  have hn : ¬ (3 ∣ m+1 ∧ ∃ w : ℕ, (m+1)/3=2^w) := by
    rintro ⟨div,w,e⟩
    have eq := Nat.div_mul_cancel div
    by_cases hw : a≤w
    · have p := Nat.pow_le_pow_right (by decide : 0<2) hw
      omega
    · have p := Nat.pow_le_pow_right (by decide : 0<2) (show w+1≤a by omega)
      rw [pow_succ] at p
      omega
  simp [duration,show m≠1 by omega,ho,hn]

private theorem duration_long (m a : ℕ) (ho : Odd m) (hm : 1 < m)
    (e : m+1=3*2^a) : duration m=2^a+3 := by
  have div : 3 ∣ m+1 := ⟨2^a,e⟩
  have q : (m+1)/3=2^a := by omega
  simp [duration,show m≠1 by omega, ho,div,q,Nat.add_comm]

private def Packet (m u a : ℕ) : Prop :=
  1≤a ∧ m+3≤3*2^a ∧ 3*2^a<2*(m+3) ∧ 2*(m+3)=u+1+3*2^a

private theorem packet_step {m u a : ℕ} (w : Wall m u) (hp : Packet m u a) :
    ∃ v b, Nonempty (Wall (m+2) v) ∧ Packet (m+2) v b ∧
      Block (m+1) 1 ∧ Block (m+2) (duration (m+2)) := by
  obtain ⟨apos,cap,low,link⟩ := hp
  have ho : Odd (m+2) := w.odd.add_even (by decide)
  by_cases atCap : m+3=3*2^a
  · obtain ⟨nw,ev,od⟩ := extraordinary w a apos atCap (by omega)
    refine ⟨3,a+1,nw,?_,ev,?_⟩
    · unfold Packet; rw [pow_succ]
      have p : 2≤2^a := by simpa using Nat.pow_le_pow_right (by decide : 0<2) apos
      omega
    · rw [duration_long _ _ ho (by omega) (by omega : m+2+1=3*2^a)]; exact od
  · obtain ⟨nw,ev,od⟩ := ordinary w (by omega)
    refine ⟨u+4,a,nw,?_,ev,?_⟩
    · unfold Packet
      obtain ⟨l,hl⟩ := w.odd
      obtain ⟨b,rfl⟩ : ∃ b, a=b+1 := ⟨a-1,by omega⟩
      rw [pow_succ] at *
      omega
    · rw [duration_regular _ a ho (by omega) (by omega) (by omega)]; exact od

private theorem packets (i : ℕ) : ∃ u a, Nonempty (Wall (2*i+1) u) ∧ Packet (2*i+1) u a ∧
    Block (2*i+1) (duration (2*i+1)) ∧ (i=0 ∨ Block (2*i) 1) := by
  induction i with
  | zero =>
    refine ⟨1,1,first_wall,by norm_num [Packet],?_,Or.inl rfl⟩
    simpa [duration] using first_block
  | succ i ih =>
    obtain ⟨u,a,⟨w⟩,hp,_,_⟩ := ih
    obtain ⟨v,b,nw,hp',ev,od⟩ := packet_step w hp
    rw [show 2*(i+1)=2*i+1+1 by omega]
    exact ⟨v,b,nw,hp',od,Or.inr ev⟩

theorem orbit_blocks (m : ℕ) (hm : 0 < m) : ∃ start : ℕ, ∀ t : ℕ,
    orbitHeight t=m ↔ start≤t ∧ t < start+duration m := by
  obtain ⟨u,a,nw,hp,odd,even⟩ := packets (m/2)
  rcases Nat.even_or_odd m with he|ho
  · have eq : 2*(m/2)=m := by obtain ⟨l,hl⟩ := he; omega
    have h : duration m=1 := by simp [duration,show m≠1 by obtain ⟨l,hl⟩ := he; omega,he]
    rw [←eq] at h ⊢
    rw [h]
    exact even.resolve_left (by omega)
  · have eq : 2*(m/2)+1=m := by obtain ⟨l,hl⟩ := ho; omega
    simpa only [eq,Block] using odd
end OMA.S_oeis_a045999

namespace OMA.S_oeis_a045999

theorem solved : type_of% @main := by
  refine ⟨rfl,?_,fun t => ⟨orbitHeight t,orbit_pos t,length_orbit t⟩,?_⟩
  · intro i j hij
    change (word (i+1)).length ≤ (word (j+1)).length
    rw [length_orbit,length_orbit]
    exact Nat.mul_le_mul_left _ (height_mono hij)
  · intro m hm
    obtain ⟨start,h⟩ := orbit_blocks m hm
    refine ⟨start, fun t => ?_⟩
    rw [length_orbit,← h t]
    omega

end OMA.S_oeis_a045999

theorem OMA.solution : type_of% @OMA.S_oeis_a045999.main := OMA.S_oeis_a045999.solved

