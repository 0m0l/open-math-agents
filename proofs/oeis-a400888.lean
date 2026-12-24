import OMAStatements.S_oeis_a400888
import Mathlib

namespace OMA.Aux400888

open OMA.S_oeis_a400888

abbrev Entry := ℕ × Bool
def codes (m : Bool) (l : List Entry) : List ℕ :=
  l.flatMap (fun e => if e.2=m then [e.1] else [])
def liftCode (flip : Bool) (h z : ℕ) : ℕ :=
  2*(2*(z/2)+h)+(if flip then 1-z%2 else z%2)
def grow : Entry → List Entry
  | (z,true) => [(liftCode false 1 z,true),(liftCode true 0 z,false)]
  | (z,false) => [(liftCode false 0 z,false)]
def next (l : List Entry) := l.flatMap grow
def sorted (l : List Entry) := l.Pairwise fun a b => b.1/2<a.1/2
def models (n : ℕ) (l : List Entry) : Prop := sorted l ∧
    (codes false l).Perm (cells n) ∧ (codes true l).Perm (cells (n+1))

private theorem codes_nil (b : Bool) : codes b []=[] := rfl

private theorem code_mark (l : List Entry) : codes true (next l) = (codes true l).map (liftCode false 1) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rcases a with ⟨z,b⟩; cases b <;> simp_all [codes,next,grow,List.flatMap_append]

private theorem code_reg (l : List Entry) : (codes false (next l)).Perm
    ((codes true l).map (liftCode true 0) ++ (codes false l).map (liftCode false 0)) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rcases a with ⟨z,b⟩
    cases b
    · let u := liftCode false 0 z
      change (u :: codes false (next l)).Perm (_ ++ (u :: _))
      exact (ih.cons u).trans List.perm_middle.symm
    · exact ih.cons _

private theorem row_bounds (e v : Entry) (h : v ∈ grow e) :
    2*(e.1/2) ≤ v.1/2 ∧ v.1/2 ≤ 2*(e.1/2)+1 := by
  rcases e with ⟨z,b⟩
  cases b <;> simp [grow] at h <;> rcases h with rfl | rfl <;> simp [liftCode] <;> omega

private theorem sorted_next {l : List Entry} (h : sorted l) : sorted (next l) := by
  unfold sorted next
  rw [List.pairwise_flatMap]
  refine ⟨?_,?_⟩
  · intro a ha
    rcases a with ⟨z,b⟩; cases b <;> simp [grow,liftCode] <;> omega
  · apply h.imp
    intro a b hab u hu v hv
    have h₁ := row_bounds a u hu
    have h₂ := row_bounds b v hv
    omega

private theorem advance {n : ℕ} {l : List Entry} (hn : n%3=1) (h : models n l) :
    models (2*n+2) (next l) := by
  have reg : cells (2*n+2) = (cells (n+1)).map (liftCode true 0) ++ (cells n).map (liftCode false 0) := by
    rw [cells]
    simp [show (2*n+2)/2=n+1 by omega,show (n+1)%3=2 by omega,lift,Function.comp_def]
    congr 1 <;> apply List.map_congr_left <;> intro z _ <;> simp [liftCode]
  have mrk : cells (2*n+2+1) = (cells (n+1)).map (liftCode false 1) := by
    rw [cells]
    simp [show 2*n+2+1 ≠ 0 by omega,show (2*n+2+1)%2=1 by omega,
      show (2*n+2+1)/2=n+1 by omega,show (n+1)%3=2 by omega,lift,liftCode]
  refine ⟨sorted_next h.1,?_,?_⟩
  · rw [reg]
    exact (code_reg l).trans ((h.2.2.map _).append (h.2.1.map _))
  · rw [mrk,code_mark]
    exact h.2.2.map _

private theorem codes_sorted {l : List Entry} (h : sorted l) : (codes false l).Pairwise (· ≥ ·) := by
  induction l with
  | nil => simp [codes]
  | cons a l ih =>
    obtain ⟨ha,hl⟩ := List.pairwise_cons.mp h
    rcases a with ⟨z,b⟩
    cases b
    · change (z::codes false l).Pairwise _
      refine List.pairwise_cons.mpr ⟨?_,ih hl⟩
      intro i hi
      obtain ⟨e,he,hh⟩ := List.mem_flatMap.mp hi
      obtain ⟨u,b⟩ := e; cases b <;> simp at hh
      subst i
      have := ha (u,false) he
      change u/2<z/2 at this; omega
    · exact ih hl

private theorem word_of {n : ℕ} {l : List Entry} (h : models n l) :
    V n = (codes false l).map (· % 2) := by
  unfold V
  congr 1
  apply List.Perm.eq_of_pairwise' (r:=(· ≥ ·))
  · simpa only [decide_eq_true_eq] using List.pairwise_mergeSort (le:=fun a b : ℕ => decide (b≤a))
      (fun a b c h₁ h₂ => by simp only [decide_eq_true_eq] at *; omega)
      (fun a b => by simp only [Bool.or_eq_true,decide_eq_true_eq]; omega) (cells n)
  · exact codes_sorted h.1
  · exact (List.mergeSort_perm ..).trans h.2.1.symm

def predict (j : ℕ) (e : Entry) : List ℕ :=
  if e.2 then List.replicate j (1-e.1%2) else [e.1%2]
def words (j : ℕ) (l : List Entry) := l.flatMap (predict j)

private theorem words_zero (l : List Entry) : words 0 l=(codes false l).map (·%2) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    obtain ⟨z,b⟩ := a; cases b <;> simp_all [words,codes,predict]

private theorem words_step (j : ℕ) (l : List Entry) : words j (next l) = words (j+1) l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rcases a with ⟨z,b⟩; cases b <;>
      simp only [words,next,List.flatMap_cons,List.flatMap_append] at ih ⊢ <;>
      rw [ih] <;> simp [grow,predict,liftCode,List.replicate_succ',Nat.mod_eq_of_lt (show 1-z%2<2 by omega)]

def idx (base : ℕ) : ℕ → ℕ
  | 0 => base
  | j+1 => 2*idx base j+2

private theorem family {base : ℕ} {l : List Entry} (hn : base%3=1) (h : models base l) (j : ℕ) :
    V (idx base j)=words j l := by
  induction j generalizing base l with
  | zero => exact (word_of h).trans (words_zero l).symm
  | succ j ih =>
    have advance_idx (n k : ℕ) : idx n (k+1)=idx (2*n+2) k := by
      induction k with
      | zero => rfl
      | succ k hk => change 2*idx n (k+1)+2 = 2*idx (2*n+2) k+2; rw [hk]
    rw [advance_idx,ih (by omega) (advance hn h),words_step]

private def seedTwo : List Entry := [(11,true),(8,false),(4,false),(2,true),(1,false)]

private theorem seed_two : models 4 seedTwo := by
  unfold models sorted
  decide +kernel

private abbrev zeros (n : ℕ) := List.replicate n 0
private abbrev ones (n : ℕ) := List.replicate n 1

private theorem wtwo (j : ℕ) : V (idx 4 j)=zeros (j+2) ++ ones (j+1) := by
  rw [family (by decide) seed_two]
  simp [words,seedTwo,predict,zeros,ones,List.replicate_succ',List.append_assoc]

private abbrev update (p : ℕ × ℕ) (b : ℕ) :=
  if b=1 then (p.1+p.2,p.2) else (p.1,p.1+p.2)

private theorem scan0 (j x y : ℕ) : (zeros j).foldl update (x,y)=(x,j*x+y) := by
  induction j generalizing x y with
  | zero => simp [zeros]
  | succ j ih => simp [zeros,List.replicate_succ,update] at *; rw [ih]; congr 1 <;> ring

private theorem scan1 (j x y : ℕ) : (ones j).foldl update (x,y)=(x+j*y,y) := by
  induction j generalizing x y with
  | zero => simp [ones]
  | succ j ih => simp [ones,List.replicate_succ,update] at *; rw [ih]; congr 1 <;> ring

private theorem at_two (j : ℕ) : a (idx 4 j)=(j+2)*Int.gcd ((j:ℤ)+1) 2 := by
  unfold a
  rw [wtwo]
  change Int.gcd (((zeros (j+2) ++ ones (j+1)).foldl update (1,1)).1 -
    ((zeros (j+2) ++ ones (j+1)).count 0 : ℤ))
    (((zeros (j+2) ++ ones (j+1)).foldl update (1,1)).2 + ((zeros (j+2) ++ ones (j+1)).count 1 : ℤ)) = _
  rw [List.foldl_append,scan0,scan1]
  simp only [zeros,ones,List.count_append,List.count_replicate]
  norm_num
  push_cast
  rw [show (1+((j:ℤ)+1)*((j:ℤ)+2+1))-((j:ℤ)+2)=((j:ℤ)+2)*((j:ℤ)+1) by ring,
      show ((j:ℤ)+2+1)+((j:ℤ)+1)=((j:ℤ)+2)*2 by ring,Int.gcd_mul_left]
  change (j+2)*_ = _
  rfl

theorem even_values (m : ℕ) (h : 0 < m) (he : m%2=0) : ∃ n, a n=m := by
  obtain ⟨j,rfl⟩ : ∃ j, m=j+2 := ⟨m-2,by omega⟩
  refine ⟨idx 4 j,?_⟩
  rw [at_two]
  have e : Int.gcd ((j:ℤ)+1) 2 = 1 := by
    change Nat.gcd (j+1) 2=1
    rw [Nat.gcd_comm,Nat.gcd_rec,show (j+1)%2=1 by omega]
    decide
  simp [e]

private theorem periodic_gcd {x y a b : ℤ} {D : ℕ}
    (h : x.gcd y ∣ D) (h' : a.gcd b ∣ D)
    (hx : x ≡ a [ZMOD (D:ℤ)]) (hy : y ≡ b [ZMOD (D:ℤ)]) : x.gcd y = a.gcd b := by
  have forward {x y a b : ℤ} (g : x.gcd y ∣ D)
      (u : x ≡ a [ZMOD (D:ℤ)]) (v : y ≡ b [ZMOD (D:ℤ)]) : x.gcd y ∣ a.gcd b := by
    have H := Int.natCast_dvd_natCast.mpr g
    exact Int.dvd_gcd ((u.of_dvd H).dvd_iff.mp (Int.gcd_dvd_left ..)) ((v.of_dvd H).dvd_iff.mp (Int.gcd_dvd_right ..))
  exact Nat.dvd_antisymm (forward h hx hy) (forward h' hx.symm hy.symm)

end OMA.Aux400888
namespace OMA.Aux400888

set_option maxHeartbeats 6000000 in

theorem char_two_obstruction {K : Type*} [Field K] [CharP K 2] (x d s : K)
    (h0 : d^2 + d*s*(x^4 + x^3 + x^2 + x) + s^2 = 1)
    (h1 : d^2*(x^2 + x + 1) + d*s + s^2*(x^10 + x^9 + x^7 + x) = 1)
    (h2 : d^2*x + d*s + s^2*(x^9 + x^7 + x^6 + x + 1) = x + 1)
    : False := by
  have two : (2 : K) = 0 := by exact_mod_cast CharP.cast_eq_zero K 2
  have c0 : (x^12 + x^11 + x^10 + x^8 + x^6 + x^4 + x) * (d^2) = x^15 + x^14 + x^13 + x^11 + x^10 + x^8 + x^7 + x^5 + x^2 + 1 := by
    linear_combination (x^10 + x^6 + 1)*h0 + (x^13 + x^12 + x^10 + x^7 + x^5 + x + 1)*h1 + (x^14 + x^11 + x^9 + x^8 + x^5 + x^4 + x^3 + x^2 + 1)*h2 + (-d^2*x^15 - d^2*x^14 - d^2*x^13 - d^2*x^12 - d^2*x^10 - d^2*x^9 - d^2*x^7 - d^2*x^6 - d^2*x^5 - d^2*x^3 - d^2*x^2 - d^2*x - d^2 - d*s*x^14 - d*s*x^13 - d*s*x^12 - d*s*x^11 - d*s*x^10 - d*s*x^9 - d*s*x^8 - d*s*x^7 - d*s*x^5 - d*s*x^4 - d*s*x^3 - d*s*x^2 - d*s*x - d*s - s^2*x^23 - s^2*x^22 - s^2*x^21 - 2*s^2*x^20 - s^2*x^19 - s^2*x^18 - 2*s^2*x^17 - s^2*x^16 - 2*s^2*x^15 - 3*s^2*x^14 - s^2*x^13 - 2*s^2*x^12 - 3*s^2*x^11 - 3*s^2*x^10 - 3*s^2*x^9 - 2*s^2*x^8 - s^2*x^7 - 2*s^2*x^6 - s^2*x^5 - s^2*x^4 - s^2*x^3 - s^2*x^2 - s^2*x - s^2 + x^12 + x^10 + x^9 + x^6 + x^5 + x^4 + x^3 + x + 1)*two
  have c1 : (x^12 + x^11 + x^10 + x^8 + x^6 + x^4 + x) * (d*s) = x^11 + x + 1 := by
    linear_combination (x^8 + x^6 + x^3 + x^2 + 1)*h0 + (x^9 + x^7 + x^6 + 1)*h1 + (x^10 + x^9 + x^7 + x^2 + 1)*h2 + (-d^2*x^11 - d^2*x^10 - d^2*x^9 - 2*d^2*x^8 - d^2*x^7 - d^2*x^6 - d^2*x^3 - d^2*x^2 - d^2*x - d^2 - d*s*x^10 - 2*d*s*x^9 - 2*d*s*x^7 - d*s*x^6 - d*s*x^5 - d*s*x^4 - d*s*x^3 - d*s*x^2 - d*s - s^2*x^19 - s^2*x^18 - s^2*x^17 - 3*s^2*x^16 - s^2*x^15 - s^2*x^14 - s^2*x^13 - s^2*x^11 - 2*s^2*x^10 - 2*s^2*x^9 - 2*s^2*x^8 - 2*s^2*x^7 - s^2*x^6 - s^2*x^3 - s^2*x^2 - s^2*x - s^2 + x^10 + x^9 + x^8 + x^7 + x^6 + x^3 + x^2 + 1)*two
  have c2 : (x^12 + x^11 + x^10 + x^8 + x^6 + x^4 + x) * (s^2) = x^7 + x^6 + x^4 + x^2 + 1 := by
    linear_combination (x^2 + 1)*h0 + (x^5 + x^4 + x^3 + x^2 + 1)*h1 + (x^6 + x^4 + x^3 + x + 1)*h2 + (-d^2*x^7 - d^2*x^6 - 2*d^2*x^5 - 2*d^2*x^4 - d^2*x^3 - 2*d^2*x^2 - d^2*x - d^2 - d*s*x^6 - d*s*x^5 - 2*d*s*x^4 - 2*d*s*x^3 - d*s*x^2 - d*s*x - d*s - s^2*x^15 - s^2*x^14 - 2*s^2*x^13 - 2*s^2*x^12 - s^2*x^11 - 2*s^2*x^10 - 2*s^2*x^9 - 2*s^2*x^7 - s^2*x^6 - s^2*x^5 - s^2*x^4 - s^2*x^3 - s^2*x^2 - s^2*x - s^2 + x^5 + x^4 + x^3 + x^2 + x + 1)*two
  have ident : (x^11 + x + 1)^2 - (x^15 + x^14 + x^13 + x^11 + x^10 + x^8 + x^7 + x^5 + x^2 + 1)*(x^7 + x^6 + x^4 + x^2 + 1) = x*(x^12 + x^11 + x^10 + x^8 + x^6 + x^4 + x) := by
    linear_combination (-x^21 - x^20 - x^19 - x^18 - 2*x^17 - x^16 - 2*x^15 - 2*x^14 - 2*x^13 - x^12 - x^11 - x^10 - 2*x^9 - x^8 - 2*x^7 - x^6 - x^5 - x^4 - x^2 + x)*two
  have z : x*(x^12 + x^11 + x^10 + x^8 + x^6 + x^4 + x)=0 := by
    rw [← ident, ← c1, ← c0, ← c2]
    ring
  have hd : x^12 + x^11 + x^10 + x^8 + x^6 + x^4 + x = 0 := by
    rcases mul_eq_zero.mp z with hx | hD
    · simp [hx]
    · exact hD
  have hb : x^11 + x + 1=0 := by simpa [hd] using c1.symm
  have bad : (1:K)=0 := by
    linear_combination (x^9 + x^8 + x^7 + x^5 + x^2 + x + 1)*hd + (x^10 + x^8 + x^6 + x^4 + x^2 + 1)*hb + (-x^21 - x^20 - 2*x^19 - x^18 - 2*x^17 - x^16 - 2*x^15 - x^14 - 3*x^13 - 2*x^12 - 3*x^11 - 2*x^10 - 2*x^9 - 2*x^8 - x^7 - 2*x^6 - x^5 - x^4 - x^3 - x^2 - x)*two
  exact one_ne_zero bad

end OMA.Aux400888

namespace OMA.Aux400888


structure Quad (K : Type*) where
  a : K
  b : K
  c : K
  e : K

namespace Quad

variable {K : Type*} [CommRing K]

def one : Quad K := ⟨1,0,0,1⟩
def times (u v : Quad K) : Quad K :=
  ⟨u.a*v.a+u.b*v.c,u.a*v.b+u.b*v.e,u.c*v.a+u.e*v.c,u.c*v.b+u.e*v.e⟩
def trn (u : Quad K) : Quad K := ⟨u.a,u.c,u.b,u.e⟩
def det (u : Quad K) : K := u.a*u.e-u.b*u.c
def invUnit (u : Quad K) : Quad K := ⟨u.e,-u.b,-u.c,u.a⟩
def act (u : Quad K) (v : K × K) : K × K := (u.a*v.1+u.b*v.2,u.c*v.1+u.e*v.2)
def run (a b : K) : Quad K := ⟨1+a*b,b,a,1⟩
def pw (u : Quad K) : ℕ → Quad K
  | 0 => one
  | n+1 => times (pw u n) u
def lpw (u : Quad K) : ℕ → Quad K
  | 0 => one
  | n+1 => times u (lpw u n)
def pencil (d s : K) (u : Quad K) : Quad K := ⟨d+s*u.a,s*u.b,s*u.c,d+s*u.e⟩

private theorem assoc (u v w : Quad K) : times (times u v) w=times u (times v w) := by
  cases u; cases v; cases w; simp only [times,Quad.mk.injEq]; repeat' first | constructor | ring
private theorem ttrans (u v : Quad K) : trn (times u v)=times (trn v) (trn u) := by
  cases u; cases v; simp only [times,trn,Quad.mk.injEq]; repeat' first | constructor | ring
private theorem idleft (u : Quad K) : times one u=u := by cases u; simp [one,times]
private theorem idright (u : Quad K) : times u one=u := by cases u; simp [one,times]
private theorem det_times (u v : Quad K) : det (times u v) = det u*det v := by simp [det,times]; ring
private theorem det_run (a b : K) : det (run a b) = 1 := by simp [run,det]; ring
private theorem det_pw {u : Quad K} (h : det u=1) (n : ℕ) : det (pw u n)=1 := by
  induction n with
  | zero => simp [pw,one,det]
  | succ n ih => simp [pw,det_times,h,ih]
private theorem act_times (u v : Quad K) (w : K × K) : act (times u v) w=act u (act v w) := by
  simp only [times,act,Prod.mk.injEq]; constructor <;> ring
private theorem inv_run_act (a b : K) (w : K × K) : act (invUnit (run a b)) (act (run a b) w)=w := by
  rcases w with ⟨u,v⟩; simp only [invUnit,act,run,Prod.mk.injEq]; constructor <;> ring
private theorem pencil_pw (u : Quad K) (hu : det u=1) (n : ℕ) :
    ∃ d s : K, pw u n=pencil d s u := by
  induction n with
  | zero => exact ⟨1,0,by simp [pw,one,pencil]⟩
  | succ n ih =>
    obtain ⟨d,s,hs⟩ := ih
    refine ⟨-s,d+s*(u.a+u.e),?_⟩
    rw [pw,hs]; cases u with
    | mk a b c e =>
      simp only [det] at hu
      simp only [times,pencil,Quad.mk.injEq]
      refine ⟨?_,?_,?_,?_⟩
      · linear_combination -s*hu
      · ring
      · ring
      · linear_combination -s*hu
private theorem transfer (a z : Quad K) (hz : trn z=z) (n : ℕ) :
    times z (lpw (times (trn a) z) n) = times (trn (pw (times a z) n)) z := by
  induction n with
  | zero => change times z one=times one z; rw [idleft,idright]
  | succ n ih =>
    rw [lpw,pw,ttrans,ttrans,hz,assoc]
    simp only [assoc]
    rw [ih]

theorem no_matrix_root {L : Type*} [Field L] [CharP L 2] (x : L) (m : ℕ) :
    let A := run (x+1) x
    let Z := run (x+1) (x+1)
    let M := pw (times A Z) m
    let N := lpw (times (trn A) Z) m
    act A (act N (act M (1,1))) ≠ (x,x+1) := by
  dsimp only
  let A := run (x+1) x
  let Z := run (x+1) (x+1)
  let T := times A Z
  let M := pw T m
  let N := lpw (times (trn A) Z) m
  intro hh
  change act A (act N (act M (1,1))) = (x,x+1) at hh
  have ht : det T = 1 := by simp [T,A,Z,det_times,det_run]
  have hm : det M = 1 := det_pw ht _
  obtain ⟨d,s,hd⟩ := pencil_pw T ht m
  change M = _ at hd
  have hz : trn Z=Z := rfl
  have hN : times Z N=times (trn M) Z := transfer A Z hz _
  have he : act (trn M) (act Z (act M (1,1)))=act Z (act (invUnit A) (x,x+1)) := by
    rw [←hh]
    change _ = act Z (act (invUnit (run (x+1) x)) (act (run (x+1) x) _))
    rw [inv_run_act, ←act_times Z N, hN, act_times]
  rw [hd] at hm he
  have hu := congrArg Prod.fst he
  have hv := congrArg Prod.snd he
  dsimp [pencil,T,A,Z,act,times,trn,run,invUnit,det] at hu hv hm
  have two : (2 : L) = 0 := by exact_mod_cast CharP.cast_eq_zero L 2
  apply char_two_obstruction x d s
  · linear_combination hm + (-d*s*x^3 - 3*d*s*x^2 - 3*d*s*x - 2*d*s)*two
  · linear_combination hu + (-d^2*x - d^2 - d*s*x^6 - 6*d*s*x^5 - 19*d*s*x^4 - 37*d*s*x^3 - 46*d*s*x^2 - 34*d*s*x - 11*d*s - 4*s^2*x^9 - 22*s^2*x^8 - 71*s^2*x^7 - 168*s^2*x^6 - 294*s^2*x^5 - 385*s^2*x^4 - 371*s^2*x^3 - 251*s^2*x^2 - 108*s^2*x - 23*s^2 + x)*two
  · linear_combination hv + (-d^2 - d*s*x^5 - 5*d*s*x^4 - 13*d*s*x^3 - 20*d*s*x^2 - 18*d*s*x - 7*d*s - 4*s^2*x^8 - 17*s^2*x^7 - 50*s^2*x^6 - 104*s^2*x^5 - 156*s^2*x^4 - 169*s^2*x^3 - 127*s^2*x^2 - 59*s^2*x - 13*s^2)*two

end Quad
end OMA.Aux400888

namespace OMA.Aux400888

open Polynomial

theorem positive_width (F G : Polynomial ℤ) (hF : F.Monic) (hG : G.Monic)
    (hdeg : F.natDegree ≠ 0)
    (hc : IsCoprime (F.map (Int.castRingHom (ZMod 2))) (G.map (Int.castRingHom (ZMod 2)))) :
    ∃ k : ℕ, 0<k ∧ (F.eval (k:ℤ)).gcd (G.eval (k:ℤ)) = (F.eval (-1)).gcd (G.eval (-1)) := by
  let φ := Int.castRingHom (ZMod 2)
  let r := F.resultant G
  have hr : r≠0 := by
    intro hz
    have hne := Polynomial.resultant_ne_zero (F.map φ) (G.map φ) hc
    apply hne
    rw [hF.natDegree_map,hG.natDegree_map,Polynomial.resultant_map_map]
    change φ r=0; rw [hz,map_zero]
  obtain ⟨u,v,_,_,h⟩ := Polynomial.exists_mul_add_mul_eq_C_resultant F G le_rfl le_rfl (Or.inl hdeg)
  have bound (x : ℤ) : (F.eval x).gcd (G.eval x) ∣ r.natAbs := by
    have hz := congrArg (Polynomial.eval x) h
    simp only [eval_add,eval_mul,eval_C] at hz
    have hd : (↑((F.eval x).gcd (G.eval x)):ℤ) ∣ r := by
      rw [← show F.eval x * u.eval x + G.eval x * v.eval x = r from hz]
      exact dvd_add (dvd_mul_of_dvd_left (Int.gcd_dvd_left ..) _) (dvd_mul_of_dvd_left (Int.gcd_dvd_right ..) _)
    exact_mod_cast Int.natAbs_dvd_natAbs.mpr hd
  let n:=r.natAbs
  have hn : 0<n := Int.natAbs_pos.mpr hr
  let k:=2*n-1
  have hk : (k:ℤ) = 2*(n:ℤ)-1 := by dsimp [k]; omega
  have hcon : (k:ℤ) ≡ -1 [ZMOD (n:ℤ)] := by
    apply Int.modEq_iff_dvd.mpr; refine ⟨-2,?_⟩; rw [hk]; ring
  have hev (P : Polynomial ℤ) : P.eval (k:ℤ) ≡ P.eval (-1) [ZMOD (n:ℤ)] := by
    induction P using Polynomial.induction_on' with
    | add a b ha hb => simpa only [eval_add] using ha.add hb
    | monomial j a =>
      simp only [eval_monomial]
      exact (Int.ModEq.refl a).mul (hcon.pow j)
  exact ⟨k,by dsimp [k]; omega,periodic_gcd (D:=n) (bound _) (bound _) (hev F) (hev G)⟩

end OMA.Aux400888
namespace OMA.Aux400888.Quad

variable {K L : Type*} [CommRing K] [CommRing L]

def push (f : K →+* L) (M : Quad K) : Quad L := ⟨f M.a,f M.b,f M.c,f M.e⟩

private theorem push_times (f : K →+* L) (u v : Quad K) :
    push f (times u v)=times (push f u) (push f v) := by simp [push,times]
private theorem push_pw (f : K →+* L) (M : Quad K) (n : ℕ) :
    push f (pw M n)=pw (push f M) n := by
  induction n with
  | zero => simp [pw,push,one]
  | succ n ih => simp only [pw,push_times,ih]
private theorem push_lpw (f : K →+* L) (M : Quad K) (n : ℕ) :
    push f (lpw M n)=lpw (push f M) n := by
  induction n with
  | zero => simp [lpw,push,one]
  | succ n ih => simp only [lpw,push_times,ih]
private theorem push_trn (f : K →+* L) (M : Quad K) : push f (trn M) = trn (push f M) := rfl
private theorem push_run (f : K →+* L) (a b : K) : push f (run a b) = run (f a) (f b) := by simp [push,run]

def whole (m : ℕ) (x : K) : Quad K :=
  let A:=run (x+1) x
  let Z:=run (x+1) (x+1)
  times A (times (lpw (times (trn A) Z) m) (pw (times A Z) m))
private theorem push_whole (f : K →+* L) (m : ℕ) (x : K) :
    push f (whole m x)=whole m (f x) := by
  simp only [whole,push_times,push_pw,push_lpw,push_trn,push_run,map_add,map_one]

def emptyCount (m : ℕ) (x : K) : K := (4*(m:K)+1)*x+3*(m:K)+1
def firstCoord (m : ℕ) (x : K) : K := (whole m x).a+(whole m x).b-emptyCount m x
def secondCoord (m : ℕ) (x : K) : K := (whole m x).c+(whole m x).e+(emptyCount m x-1)

private theorem map_first (f : K →+* L) (m : ℕ) (x : K) :
    f (firstCoord m x)=firstCoord m (f x) := by
  have h:=push_whole f m x
  have ha:=congrArg Quad.a h; have hb:=congrArg Quad.b h
  simp only [push] at ha hb
  simp [firstCoord,emptyCount,ha,hb,map_ofNat]
private theorem map_second (f : K →+* L) (m : ℕ) (x : K) :
    f (secondCoord m x)=secondCoord m (f x) := by
  have h:=push_whole f m x
  have ha:=congrArg Quad.c h; have hb:=congrArg Quad.e h
  simp only [push] at ha hb
  simp [secondCoord,emptyCount,ha,hb,map_ofNat]

open Polynomial

theorem parity_coprime (m : ℕ) (hm : Odd m) :
    IsCoprime ((firstCoord m (X : Polynomial ℤ)).map (Int.castRingHom (ZMod 2)))
      ((secondCoord m (X : Polynomial ℤ)).map (Int.castRingHom (ZMod 2))) := by
  let R := Polynomial (ZMod 2)
  let F : R := firstCoord m X
  let G : R := secondCoord m X
  suffices hf : IsCoprime F G by
    let f := Polynomial.mapRingHom (Int.castRingHom (ZMod 2))
    have h₁:=map_first f m X
    have h₂:=map_second f m X
    change IsCoprime (f (firstCoord m X)) (f (secondCoord m X))
    rw [h₁,h₂]; simpa [f,F,G] using hf
  by_contra hn
  let I : Ideal R:=Ideal.span {F,G}
  have hI : I≠⊤ := by
    intro h
    have h1 : (1:R) ∈ I := by rw [h]; trivial
    obtain ⟨a,b,he⟩ := Ideal.mem_span_pair.mp h1
    exact hn ⟨a,b,he⟩
  obtain ⟨J,hJ,hIJ⟩ := I.exists_le_maximal hI
  letI : J.IsMaximal:=hJ
  let E:=R ⧸ J
  letI : Field E:=Ideal.Quotient.field J
  let φ := Ideal.Quotient.mk J
  letI : CharP E 2 := charP_of_injective_ringHom (φ.comp (Polynomial.C : ZMod 2 →+* R)).injective 2
  let x : E := φ X
  have hzero (a : R) (ha : a∈I) : φ a=0 := (Ideal.Quotient.eq_zero_iff_mem).mpr (hIJ ha)
  have hf : firstCoord m x=0 := (map_first φ m X).symm.trans (hzero F (Ideal.subset_span (by simp)))
  have hg : secondCoord m x=0 := (map_second φ m X).symm.trans (hzero G (Ideal.subset_span (by simp)))
  have htw : (2:E)=0 := by exact_mod_cast CharP.cast_eq_zero E 2
  obtain ⟨j,hj⟩:=hm
  have hmo : (m:E)=1 := by rw [hj]; push_cast; linear_combination (j:E)*htw
  have he : emptyCount m x=x := by
    dsimp [emptyCount]; rw [hmo]; linear_combination (2*x+2)*htw
  refine (no_matrix_root x m) ?_
  rw [←act_times,←act_times]
  change act (times (times _ _) _) _=_
  rw [assoc]
  change act (whole m x) (1,1)=(x,x+1)
  simp only [act,mul_one,Prod.mk.injEq]
  simp only [firstCoord,secondCoord,he] at hf hg
  exact ⟨by linear_combination hf,by linear_combination hg - x*htw⟩

end OMA.Aux400888.Quad
namespace OMA.Aux400888.Quad
private theorem at_neg_up (m : ℕ) :
    pw (⟨1,-1,0,1⟩ : Quad ℤ) m=⟨1,-(m:ℤ),0,1⟩ := by
  induction m with
  | zero => simp [pw,one]
  | succ m ih => rw [pw,ih]; simp [times] <;> omega
private theorem at_neg_down (m : ℕ) :
    lpw (⟨1,0,-1,1⟩ : Quad ℤ) m=⟨1,0,-(m:ℤ),1⟩ := by
  induction m with
  | zero => simp [lpw,one]
  | succ m ih => rw [lpw,ih]; simp [times] <;> omega

theorem virtual_value (m : ℕ) :
    (firstCoord m (-1:ℤ)).gcd (secondCoord m (-1:ℤ))=m := by
  have hA : run ((-1:ℤ)+1) (-1) = ⟨1,-1,0,1⟩ := by norm_num [run]
  have hZ : run ((-1:ℤ)+1) (-1+1)=one := by norm_num [run,one]
  have hp : firstCoord m (-1:ℤ) = -(m:ℤ)*((m:ℤ)-1) := by
    simp only [firstCoord,whole,hA,hZ,idright,trn,at_neg_up,at_neg_down]; simp only [times,emptyCount]; ring
  have hq : secondCoord m (-1:ℤ) = (m:ℤ)*((m:ℤ)-2) := by
    simp only [secondCoord,whole,hA,hZ,idright,trn,at_neg_up,at_neg_down]; simp only [times,emptyCount]; ring
  rw [hp,hq]
  apply Nat.dvd_antisymm
  · apply Int.gcd_dvd_iff.mpr; exact ⟨-1,-1,by ring⟩
  · apply Int.dvd_gcd
    · exact ⟨1-(m:ℤ),by ring⟩
    · exact dvd_mul_right .. 
end OMA.Aux400888.Quad
namespace OMA.Aux400888.Quad
open Polynomial
private abbrev DPoly := Polynomial ℤ
private def Flow (M : Quad DPoly) (k : ℕ) : Prop :=
  ∀ (v : DPoly × DPoly) (n : ℕ), v.1.IsMonicOfDegree n → v.2.natDegree ≤ n →
    (act M v).1.IsMonicOfDegree (n+k) ∧ (act M v).2.natDegree ≤ n+k

private theorem run_degrees (u w : DPoly) (hu : u.IsMonicOfDegree 1) (hw : w.IsMonicOfDegree 1)
    (v : DPoly × DPoly) (n : ℕ) (hv : v.1.IsMonicOfDegree n) (hl : v.2.natDegree ≤ n) :
    (act (run u w) v).1.IsMonicOfDegree (n+2) ∧ (act (run u w) v).2.IsMonicOfDegree (n+1) := by
  have hy : (u*v.1+v.2).IsMonicOfDegree (n+1) := by
    convert (hu.mul hv).add_right (show v.2.natDegree<1+n by omega) using 1 <;> omega
  have hx := (hw.mul hy).add_left (p:=v.1) (by rw [hv.natDegree_eq]; omega)
  have hx' : (act (run u w) v).1=v.1+w*(u*v.1+v.2) := by simp [act,run]; ring
  have hy' : (act (run u w) v).2=u*v.1+v.2 := by simp [act,run]
  rw [hx',hy']; exact ⟨by convert hx using 1 <;> omega,hy⟩

private theorem flow_run {u w : DPoly} (hu : u.IsMonicOfDegree 1) (hw : w.IsMonicOfDegree 1) :
    Flow (run u w) 2 := by
  intro v n h l; obtain ⟨a,b⟩:= run_degrees _ _ hu hw v n h l
  exact ⟨a,by rw [b.natDegree_eq]; omega⟩
private theorem flow_one : Flow (one : Quad DPoly) 0 := by
  intro v n a b; simpa [act,one] using And.intro a b
private theorem flow_times {a b : Quad DPoly} {i j : ℕ} (ha : Flow a i) (hb : Flow b j) :
    Flow (times a b) (i+j) := by
  intro v n h l
  obtain ⟨p,q⟩:=hb v n h l
  rw [act_times]
  simpa only [show n+(i+j)=n+j+i by omega] using ha _ _ p q
private theorem flow_pw {a : Quad DPoly} {k : ℕ} (h : Flow a k) (m : ℕ) :
    Flow (pw a m) (m*k) ∧ Flow (lpw a m) (m*k) := by
  induction m with
  | zero => simpa [pw,lpw] using And.intro flow_one flow_one
  | succ m ih =>
    constructor
    · simpa only [pw,Nat.succ_mul] using flow_times ih.1 h
    · simpa only [lpw,Nat.succ_mul,Nat.add_comm k] using flow_times h ih.2

theorem family_gcd (m : ℕ) (hm : Odd m) : ∃ k : ℕ, 0<k ∧
    (firstCoord m (k:ℤ)).gcd (secondCoord m (k:ℤ))=m := by
  let x : DPoly:=X
  let A:=run (x+1) x
  let Z:=run (x+1) (x+1)
  have h1 : x.IsMonicOfDegree 1 := isMonicOfDegree_X ℤ
  have h2 : (x+1).IsMonicOfDegree 1 := by simpa [x] using isMonicOfDegree_X_add_one (1:ℤ)
  have hA : Flow A 2 := flow_run h2 h1
  have hZ : Flow Z 2 := flow_run h2 h2
  have hB : Flow (trn A) 2 := by
    have eq : trn A = run x (x+1) := by simp [A,trn,run,mul_comm]
    rw [eq]; exact flow_run h1 h2
  let v:=act (times (lpw (times (trn A) Z) m) (pw (times A Z) m)) (1,1)
  have ha:=flow_times (flow_pw (flow_times hB hZ) m).2 (flow_pw (flow_times hA hZ) m).1
  obtain ⟨p,q⟩:=ha (1,1) 0 (by simp) (by simp)
  let n:=0+(m*(2+2)+m*(2+2))
  obtain ⟨u,w⟩:=run_degrees (x+1) x h2 h1 v n p q
  have eq : act A v=act (whole m x) (1,1) := (act_times ..).symm
  change (act A v).1.IsMonicOfDegree _ at u
  change (act A v).2.IsMonicOfDegree _ at w
  rw [eq] at u w
  simp only [act,mul_one] at u w
  let c:ℤ:=4*(m:ℤ)+1
  let d:ℤ:=3*(m:ℤ)+1
  have ec : emptyCount m x = C c*X+C d := by simp [emptyCount,c,d,x]; ring
  have hc : (emptyCount m x).natDegree ≤ 1 := by rw [ec]; compute_degree
  have hd : (emptyCount m x-1).natDegree ≤ 1 := by rw [ec]; compute_degree
  have hp : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; simpa using hm)
  have hn : 0 < n := by dsimp [n]; omega
  have hf := u.sub (q:=emptyCount m x) (by omega)
  have hg := w.add_right (q:=emptyCount m x-1) (by omega)
  change (firstCoord m x).IsMonicOfDegree _ at hf
  change (secondCoord m x).IsMonicOfDegree _ at hg
  obtain ⟨k,hk,he⟩ := OMA.Aux400888.positive_width _ _ hf.monic hg.monic (by rw [hf.natDegree_eq]; omega) (parity_coprime m hm)
  have ev1 (z : ℤ) : (firstCoord m x).eval z = firstCoord m z := by
    simpa [x] using map_first (Polynomial.evalRingHom z) m X
  have ev2 (z : ℤ) : (secondCoord m x).eval z = secondCoord m z := by
    simpa [x] using map_second (Polynomial.evalRingHom z) m X
  simp only [ev1,ev2] at he
  exact ⟨k,hk,he.trans (virtual_value m)⟩
end OMA.Aux400888.Quad
namespace OMA.Aux400888
open OMA.S_oeis_a400888
open Quad
private def goodWord (w : List ℕ) (M : Quad ℤ) : Prop :=
  ∀ a b : ℕ, let t:=w.foldl update (a,b); ((t.1:ℤ),(t.2:ℤ))=act M ((a:ℤ),(b:ℤ))
private def runWord (u v : ℕ) := zeros u ++ ones v
private theorem goodRun (u v : ℕ) : goodWord (runWord u v) (run (u:ℤ) v) := by
  intro a b; simp only [runWord,List.foldl_append,scan0,scan1,act,run,Prod.mk.injEq]; push_cast; constructor <;> ring
private theorem goodAppend {p q : List ℕ} {A B : Quad ℤ} (h : goodWord p A) (j : goodWord q B) :
    goodWord (p++q) (times B A) := by
  intro a b; simp only [List.foldl_append,act_times]
  let t:=p.foldl update (a,b)
  exact (j t.1 t.2).trans (congrArg (act B) (h a b))
private theorem goodNil : goodWord [] (one : Quad ℤ) := by intro a b; simp [one,act]
private def repW (w : List ℕ) : ℕ → List ℕ | 0=>[] | n+1=>w++repW w n
private def postW (w : List ℕ) : ℕ → List ℕ | 0=>[] | n+1=>postW w n++w
private theorem goodRep {w : List ℕ} {M : Quad ℤ} (h : goodWord w M) (n : ℕ) :
    goodWord (repW w n) (pw M n) ∧ goodWord (postW w n) (lpw M n) := by
  induction n with
  | zero => exact ⟨goodNil,goodNil⟩
  | succ n ih => exact ⟨goodAppend h ih.1,goodAppend ih.2 h⟩
private theorem count_rep (w : List ℕ) (n b : ℕ) :
    (repW w n).count b=n*(w.count b) ∧ (postW w n).count b=n*(w.count b) := by
  induction n with
  | zero => simp [repW,postW]
  | succ n ih => simp [repW,postW,ih.1,ih.2,Nat.succ_mul,add_comm]

def candidateWord (m k : ℕ) : List ℕ :=
  let z:=runWord (k+1) (k+1)
  repW (z++runWord (k+1) k) m ++ (postW (z++runWord k (k+1)) m ++ runWord (k+1) k)

theorem column_value {m k i : ℕ} (h : V i=candidateWord m k) :
    OMA.S_oeis_a400888.a i=(firstCoord m (k:ℤ)).gcd (secondCoord m (k:ℤ)) := by
  let z:=runWord (k+1) (k+1)
  let u:=runWord (k+1) k
  let v:=runWord k (k+1)
  have hZ:=goodRun (k+1) (k+1)
  have hU:=goodRun (k+1) k
  have hV:=goodRun k (k+1)
  have hc :=goodAppend (goodRep (goodAppend hZ hU) m).1 (goodAppend (goodRep (goodAppend hZ hV) m).2 hU)
  have hv:=hc 1 1
  change (((sternVector (candidateWord m k)).1:ℤ),((sternVector (candidateWord m k)).2:ℤ))=_ at hv
  push_cast at hv
  have htr : trn (run ((k:ℤ)+1) k) = run (k:ℤ) ((k:ℤ)+1) := by simp [trn,run,mul_comm]
  rw [Quad.assoc,←htr] at hv
  change _=act (whole m (k:ℤ)) (1,1) at hv
  have hp:=congrArg Prod.fst hv; have hq:=congrArg Prod.snd hv
  dsimp only [act] at hp hq
  simp only [mul_one] at hp hq
  have hz : (candidateWord m k).count 0=(4*m+1)*k+3*m+1 := by
    simp [candidateWord,List.count_append,(count_rep _ _ _).1,(count_rep _ _ _).2,runWord,zeros,ones,List.count_replicate]; ring
  have ho : (candidateWord m k).count 1=(4*m+1)*k+3*m := by
    simp [candidateWord,List.count_append,(count_rep _ _ _).1,(count_rep _ _ _).2,runWord,zeros,ones,List.count_replicate]; ring
  unfold OMA.S_oeis_a400888.a
  rw [h,hp,hq,hz,ho]; unfold firstCoord secondCoord emptyCount; push_cast
  congr 1 <;> ring


end OMA.Aux400888

namespace OMA.Aux400888
open OMA.S_oeis_a400888

def growL (a b c : Bool) : Entry → List Entry
  | (z,false) => [(liftCode a 1 z,false),(liftCode b 0 z,true)]
  | (z,true) => [(liftCode c 0 z,true)]
def growR (b c : Bool) : Entry → List Entry
  | (z,true) => [(liftCode b 1 z,true),(liftCode c 0 z,false)]
  | (z,false) => [(liftCode b 0 z,false)]

private theorem lc_div (f : Bool) (h z : ℕ) : liftCode f h z / 2 = 2*(z/2)+h := by
  cases f <;> simp [liftCode] <;> omega
private theorem lc_mod (f : Bool) (h z : ℕ) : liftCode f h z % 2 = if f then 1 - z%2 else z%2 := by
  cases f <;> simp [liftCode] <;> omega

private theorem sorted_flatMap (g : Entry → List Entry)
    (hb : ∀ e v, v ∈ g e → 2*(e.1/2) ≤ v.1/2 ∧ v.1/2 ≤ 2*(e.1/2)+1)
    (hs : ∀ e, sorted (g e)) {l : List Entry} (h : sorted l) : sorted (l.flatMap g) := by
  unfold sorted at h ⊢
  rw [List.pairwise_flatMap]
  refine ⟨fun e _ => hs e, ?_⟩
  apply h.imp
  intro e f _ u hu v hv
  have h₁ := hb e u hu
  have h₂ := hb f v hv
  omega

private theorem growL_bounds (a b c : Bool) (e v : Entry) (h : v ∈ growL a b c e) :
    2*(e.1/2) ≤ v.1/2 ∧ v.1/2 ≤ 2*(e.1/2)+1 := by
  rcases e with ⟨z,t⟩
  cases t <;> simp [growL] at h <;> rcases h with rfl | rfl <;> simp [lc_div]

private theorem growR_bounds (b c : Bool) (e v : Entry) (h : v ∈ growR b c e) :
    2*(e.1/2) ≤ v.1/2 ∧ v.1/2 ≤ 2*(e.1/2)+1 := by
  rcases e with ⟨z,t⟩
  cases t <;> simp [growR] at h <;> rcases h with rfl | rfl <;> simp [lc_div]

private theorem growL_sorted (a b c : Bool) (e : Entry) : sorted (growL a b c e) := by
  rcases e with ⟨z,t⟩
  cases t <;> simp [sorted, growL, lc_div]

private theorem growR_sorted (b c : Bool) (e : Entry) : sorted (growR b c e) := by
  rcases e with ⟨z,t⟩
  cases t <;> simp [sorted, growR, lc_div]

private theorem codeL_false (a b c : Bool) (l : List Entry) :
    codes false (l.flatMap (growL a b c)) = (codes false l).map (liftCode a 1) := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    rcases e with ⟨z,t⟩; cases t <;> simp_all [codes,growL]

private theorem codeL_true (a b c : Bool) (l : List Entry) :
    (codes true (l.flatMap (growL a b c))).Perm
      ((codes true l).map (liftCode c 0) ++ (codes false l).map (liftCode b 0)) := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    rcases e with ⟨z,t⟩
    cases t
    · let u := liftCode b 0 z
      change (u :: codes true (l.flatMap (growL a b c))).Perm (_ ++ (u :: _))
      exact (ih.cons u).trans List.perm_middle.symm
    · exact ih.cons _

private theorem codeR_true (b c : Bool) (l : List Entry) :
    codes true (l.flatMap (growR b c)) = (codes true l).map (liftCode b 1) := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    rcases e with ⟨z,t⟩; cases t <;> simp_all [codes,growR]

private theorem codeR_false (b c : Bool) (l : List Entry) :
    (codes false (l.flatMap (growR b c))).Perm
      ((codes true l).map (liftCode c 0) ++ (codes false l).map (liftCode b 0)) := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    rcases e with ⟨z,t⟩
    cases t
    · let u := liftCode b 0 z
      change (u :: codes false (l.flatMap (growR b c))).Perm (_ ++ (u :: _))
      exact (ih.cons u).trans List.perm_middle.symm
    · exact ih.cons _

private theorem cells_odd (n : ℕ) :
    cells (2*n+1) = (cells n).map (liftCode (decide (n%3≠2)) 1) := by
  conv_lhs => rw [cells]
  rw [if_neg (show ¬ 2*n+1 = 0 by omega), if_pos (show (2*n+1)%2 = 1 by omega),
    show (2*n+1)/2 = n by omega]
  rfl

private theorem cells_even (n : ℕ) :
    cells (2*n+2) = (cells (n+1)).map (liftCode (decide ((n+1)%3≠0)) 0) ++
      (cells n).map (liftCode (decide ((n+1)%3≠2)) 0) := by
  conv_lhs => rw [cells]
  rw [if_neg (show ¬ 2*n+2 = 0 by omega), if_neg (show ¬ (2*n+2)%2 = 1 by omega),
    show (2*n+2)/2 = n+1 by omega, show n+1-1 = n by omega]
  rfl

private theorem advL {n : ℕ} {l : List Entry} {a b c : Bool}
    (ha : a = decide (n%3≠2)) (hb : b = decide ((n+1)%3≠2)) (hc : c = decide ((n+1)%3≠0))
    (h : models n l) : models (2*n+1) (l.flatMap (growL a b c)) := by
  subst ha hb hc
  refine ⟨sorted_flatMap _ (growL_bounds _ _ _) (growL_sorted _ _ _) h.1, ?_, ?_⟩
  · rw [codeL_false, cells_odd]; exact h.2.1.map _
  · rw [show 2*n+1+1 = 2*n+2 by omega, cells_even]
    exact (codeL_true _ _ _ l).trans ((h.2.2.map _).append (h.2.1.map _))

private theorem advR {n : ℕ} {l : List Entry} {b c : Bool}
    (hb : b = decide ((n+1)%3≠2)) (hc : c = decide ((n+1)%3≠0))
    (h : models n l) : models (2*n+2) (l.flatMap (growR b c)) := by
  subst hb hc
  refine ⟨sorted_flatMap _ (growR_bounds _ _) (growR_sorted _ _) h.1, ?_, ?_⟩
  · rw [cells_even]
    exact (codeR_false _ _ l).trans ((h.2.2.map _).append (h.2.1.map _))
  · rw [codeR_true, show 2*n+2+1 = 2*(n+1)+1 by omega, cells_odd]
    exact h.2.2.map _

private def seedOne : List Entry := [(5,true),(2,false),(0,true)]

private theorem seed_one : models 1 seedOne := by
  unfold models sorted
  decide +kernel

private def chain : ℕ → List Entry
  | 0 => seedOne
  | j+1 => next (chain j)

private theorem idx_mod {b : ℕ} (hb : b%3=1) (j : ℕ) : idx b j % 3 = 1 := by
  induction j with
  | zero => exact hb
  | succ j ih => change (2*idx b j+2)%3 = 1; omega

private theorem chain_models (j : ℕ) : models (idx 1 j) (chain j) := by
  induction j with
  | zero => exact seed_one
  | succ j ih => exact advance (idx_mod (by norm_num) j) ih

def key (e : Entry) : Bool × ℕ := (e.2, e.1%2)
def keyR : Bool × ℕ → List (Bool × ℕ)
  | (true,t) => [(true,t),(false,1-t)]
  | (false,t) => [(false,t)]

private theorem key_next (l : List Entry) : (next l).map key = (l.map key).flatMap keyR := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    rcases e with ⟨z,t⟩
    cases t <;> simp_all [next,grow,key,keyR,lc_mod]

private theorem flatMap_single {α : Type*} (f : α → List α) (x : α) (hx : f x = [x]) (n : ℕ) :
    (List.replicate n x).flatMap f = List.replicate n x := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ, List.flatMap_cons, hx, ih]; rfl

private theorem chain_keys (j : ℕ) : (chain j).map key =
    (true,1) :: (List.replicate (j+1) (false,0) ++ (true,0) :: List.replicate j (false,1)) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    change (next (chain j)).map key = _
    rw [key_next, ih, List.flatMap_cons, List.flatMap_append, List.flatMap_cons,
      flatMap_single keyR (false,0) rfl, flatMap_single keyR (false,1) rfl]
    simp [keyR, List.replicate_succ]

def blk (K : ℕ) (p : Bool × ℕ) : List ℕ :=
  if p.1 then (if p.2 = 1 then zeros K ++ 0 :: ones K ++ 1 :: zeros K
    else ones K ++ 1 :: zeros K ++ 0 :: ones K)
  else (if p.2 = 1 then 1 :: zeros K ++ ones K ++ 1 :: zeros K ++ 0 :: ones K
    else 0 :: ones K ++ zeros K ++ 0 :: ones K ++ 1 :: zeros K)

private theorem four_steps (K : ℕ) (e : Entry) :
    ((((growL true false true e).flatMap (growR true true)).flatMap (growR true false)).flatMap
      (growL true true true)).flatMap (predict K) = blk K (key e) := by
  rcases e with ⟨z,t⟩
  have hz : z%2 = 0 ∨ z%2 = 1 := by omega
  cases t <;> rcases hz with hz | hz <;> simp [growL, growR, predict, lc_mod, hz, blk, key, zeros, ones]

private theorem four_flat (K : ℕ) (l : List Entry) :
    ((((l.flatMap (growL true false true)).flatMap (growR true true)).flatMap (growR true false)).flatMap
      (growL true true true)).flatMap (predict K) = (l.map key).flatMap (blk K) := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    simp only [List.flatMap_cons, List.flatMap_append, List.map_cons]
    rw [four_steps, ih]

private theorem flatMap_rep {α : Type*} (f : α → List ℕ) (x : α) (n : ℕ) :
    (List.replicate n x).flatMap f = repW (f x) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ, List.flatMap_cons, ih]; rfl

private theorem rep_post (w : List ℕ) (n : ℕ) : repW w n = postW w n := by
  have comm : ∀ n, w ++ postW w n = postW w n ++ w := by
    intro n
    induction n with
    | zero => simp [postW]
    | succ n ih => simp only [postW]; rw [← List.append_assoc, ih]
  induction n with
  | zero => rfl
  | succ n ih => simp only [repW, postW]; rw [ih, comm]

private theorem push_left {X Y Q : List ℕ} (h : X ++ Q = Y ++ X) (j : ℕ) :
    X ++ repW Q j = repW Y j ++ X := by
  induction j with
  | zero => simp [repW]
  | succ j ih =>
    simp only [repW, List.append_assoc]
    rw [← List.append_assoc X Q, h, List.append_assoc, ih]

private theorem word_identity (K j : ℕ) :
    blk K (true,1) ++ (repW (blk K (false,0)) (j+1) ++ (blk K (true,0) ++ repW (blk K (false,1)) j)) =
      candidateWord (j+1) K := by
  let z := zeros K
  let Z := runWord (K+1) (K+1)
  let A := runWord (K+1) K
  let B := runWord K (K+1)
  have eP : blk K (true,1) = Z ++ z := by
    simp only [blk, Z, z, runWord, zeros, ones, List.replicate_succ', List.append_assoc, List.cons_append,
      List.singleton_append, List.nil_append, if_true, if_pos]
  have eQ : (Z ++ z) ++ blk K (false,0) = (Z ++ A) ++ (Z ++ z) := by
    simp only [blk, Z, A, z, runWord, zeros, ones, List.replicate_succ', List.append_assoc, List.cons_append,
      List.singleton_append]
    rfl
  have eR : z ++ blk K (true,0) = B ++ A := by
    simp only [blk, B, A, z, runWord, zeros, ones, List.replicate_succ', List.append_assoc, List.cons_append,
      List.singleton_append]
    rfl
  have eS : A ++ blk K (false,1) = (Z ++ B) ++ A := by
    simp only [blk, Z, B, A, runWord, zeros, ones, List.replicate_succ', List.append_assoc, List.cons_append,
      List.singleton_append]
    rfl
  have p1 := push_left eQ (j+1)
  have p2 := push_left eS j
  change _ = repW (Z ++ A) (j+1) ++ (postW (Z ++ B) (j+1) ++ A)
  rw [← rep_post, eP]
  calc Z ++ z ++ (repW (blk K (false,0)) (j+1) ++ (blk K (true,0) ++ repW (blk K (false,1)) j))
      = ((Z ++ z) ++ repW (blk K (false,0)) (j+1)) ++ (blk K (true,0) ++ repW (blk K (false,1)) j) := by
        simp only [List.append_assoc]
    _ = (repW (Z ++ A) (j+1) ++ (Z ++ z)) ++ (blk K (true,0) ++ repW (blk K (false,1)) j) := by rw [p1]
    _ = repW (Z ++ A) (j+1) ++ (Z ++ ((z ++ blk K (true,0)) ++ repW (blk K (false,1)) j)) := by
        simp only [List.append_assoc]
    _ = repW (Z ++ A) (j+1) ++ (Z ++ (B ++ (A ++ repW (blk K (false,1)) j))) := by
        rw [eR]; simp only [List.append_assoc]
    _ = repW (Z ++ A) (j+1) ++ (Z ++ (B ++ (repW (Z ++ B) j ++ A))) := by rw [p2]
    _ = repW (Z ++ A) (j+1) ++ (repW (Z ++ B) (j+1) ++ A) := by
        simp only [repW, List.append_assoc]

private theorem from_chain {n : ℕ} {l : List Entry} (hn : n%3 = 1) (h : models n l) (k : ℕ) :
    V (idx (2*(2*(2*(2*n+1)+2)+2)+1) k) = words k ((((l.flatMap (growL true false true)).flatMap
      (growR true true)).flatMap (growR true false)).flatMap (growL true true true)) := by
  have h1 := advL (a:=true) (b:=false) (c:=true) (by rw [hn]; decide)
    (by rw [show (n+1)%3=2 by omega]; decide) (by rw [show (n+1)%3=2 by omega]; decide) h
  have h2 := advR (b:=true) (c:=true) (by rw [show (2*n+1+1)%3=1 by omega]; decide)
    (by rw [show (2*n+1+1)%3=1 by omega]; decide) h1
  have h3 := advR (b:=true) (c:=false) (by rw [show (2*(2*n+1)+2+1)%3=0 by omega]; decide)
    (by rw [show (2*(2*n+1)+2+1)%3=0 by omega]; decide) h2
  have h4 := advL (a:=true) (b:=true) (c:=true)
    (by rw [show (2*(2*(2*n+1)+2)+2)%3=0 by omega]; decide)
    (by rw [show (2*(2*(2*n+1)+2)+2+1)%3=1 by omega]; decide)
    (by rw [show (2*(2*(2*n+1)+2)+2+1)%3=1 by omega]; decide) h3
  exact family (by omega) h4 k

theorem columns_exist (m k : ℕ) (hm : 0 < m) : ∃ i, V i = candidateWord m k := by
  obtain ⟨j, rfl⟩ : ∃ j, m = j+1 := ⟨m-1, by omega⟩
  refine ⟨_, (from_chain (idx_mod (by norm_num) j) (chain_models j) k).trans ?_⟩
  unfold words
  rw [four_flat, chain_keys, List.flatMap_cons, List.flatMap_append, List.flatMap_cons, flatMap_rep,
    flatMap_rep]
  exact word_identity k j

theorem final_main : ∀ m : ℕ, 0 < m → ∃ n : ℕ, OMA.S_oeis_a400888.a n = m := by
  intro m hm
  rcases Nat.even_or_odd m with he | ho
  · exact even_values m hm (Nat.even_iff.mp he)
  · obtain ⟨k, _, hval⟩ := Quad.family_gcd m ho
    obtain ⟨i, hi⟩ := columns_exist m k hm
    exact ⟨i, (column_value hi).trans hval⟩

end OMA.Aux400888

theorem OMA.solution : type_of% @OMA.S_oeis_a400888.main := OMA.Aux400888.final_main
