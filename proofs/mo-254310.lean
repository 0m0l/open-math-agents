import OMAStatements.S_mo_254310
import Mathlib

open OMA.S_mo_254310
namespace Toric

def Lin (f : Vec4 → ℤ) : Prop :=
  (∀ a b, f (vecAdd a b) = f a + f b) ∧
  (∀ k a, f (vecSmul k a) = k * f a)

lemma dl (b c d : Vec4) : Lin (fun a => det4 a b c d) := by
  constructor <;> intros <;> simp only [det4, vecAdd, vecSmul] <;> ring

lemma rot (a b c d : Vec4) : det4 a b c d = -det4 b c d a := by
  unfold det4 det3 det2
  ring

lemma dup (a b c : Vec4) : det4 a a b c = 0 := by
  unfold det4 det3 det2
  ring

lemma dup' (a b c : Vec4) : det4 a b a c = 0 := by
  unfold det4 det3 det2
  ring

lemma rl (s : SimpCone4) : Lin (reidSum s) := by
  have E (u : Vec4) : reidSum s u =
      det4 u s.r1 s.r2 s.r3 - det4 u s.r2 s.r3 s.r0 +
      det4 u s.r3 s.r0 s.r1 - det4 u s.r0 s.r1 s.r2 := by
    unfold reidSum cramer0 cramer1 cramer2 cramer3
    rw [rot s.r0 u, rot s.r0 s.r1 u, rot s.r1 u, rot u s.r0 s.r1 s.r2]
    ring
  constructor <;> intros <;> simp only [E, (dl _ _ _).1, (dl _ _ _).2] <;> ring

def comb (s : SimpCone4) (a b c d : ℤ) :=
  vecAdd (vecAdd (vecSmul a s.r0) (vecSmul b s.r1))
    (vecAdd (vecSmul c s.r2) (vecSmul d s.r3))

set_option maxHeartbeats 4000000 in
lemma integral {s : SimpCone4} {u : Vec4} (hs : IsSmooth s) (h : InCone s u) :
    ∃ a b c d : ℤ, 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ 0 ≤ d ∧ u = comb s a b c d := by
  obtain ⟨m,a,b,c,d,hm,ha,hb,hc,hd,e⟩ := h
  have aux (x y z : Vec4) := congrArg (fun v => det4 v x y z) e
  simp only [(dl _ _ _).1, (dl _ _ _).2] at aux
  have last (x y z : Vec4) : det4 x y z x = 0 := by
    rw [rot, rot y, rot z, dup]
    ring
  have E0 := aux s.r1 s.r2 s.r3
  have E1 := aux s.r2 s.r3 s.r0
  have E2 := aux s.r3 s.r0 s.r1
  have E3 := aux s.r0 s.r1 s.r2
  simp only [dup, dup', last, mul_zero, add_zero, zero_add] at E0 E1 E2 E3
  rw [← neg_eq_iff_eq_neg.mpr (rot s.r0 s.r1 s.r2 s.r3)] at E1
  rw [rot s.r2 s.r3 s.r0 s.r1, rot s.r3 s.r0 s.r1 s.r2, neg_neg] at E2
  rw [rot s.r3 s.r0 s.r1 s.r2] at E3
  have div (k t : ℤ) (ht : m * t = k * coneDet s ∨ m * t = k * -coneDet s) : m ∣ k := by
    rcases hs with H | H <;> rw [H] at ht <;>
      rcases ht with ht | ht <;> simp at ht <;>
      first | exact ⟨t, by omega⟩ | exact ⟨-t, by rw [mul_neg]; omega⟩
  obtain ⟨i,rfl⟩ := div a _ (.inl E0)
  obtain ⟨j,rfl⟩ := div b _ (.inr E1)
  obtain ⟨k,rfl⟩ := div c _ (.inl E2)
  obtain ⟨l,rfl⟩ := div d _ (.inr E3)
  refine ⟨i,j,k,l, nonneg_of_mul_nonneg_right ha hm, nonneg_of_mul_nonneg_right hb hm,
    nonneg_of_mul_nonneg_right hc hm, nonneg_of_mul_nonneg_right hd hm, ?_⟩
  cases u
  simp only [vecSmul, vecAdd, Vec4.mk.injEq] at e
  simp only [comb, vecSmul, vecAdd, Vec4.mk.injEq]
  obtain ⟨h0,h1,h2,h3⟩ := e
  refine ⟨?_,?_,?_,?_⟩ <;> apply mul_left_cancel₀ hm.ne' <;>
    simp only [mul_add, ← mul_assoc] <;> assumption

def F (a b c d : Vec4) := (det4 a b c d)^2

lemma swap1 (a b c d : Vec4) : F a b c d = F b a c d := by
  have e : det4 a b c d = -det4 b a c d := by
    unfold det4 det3 det2
    ring
  unfold F
  rw [e, neg_sq]

lemma cycleF (a b c d : Vec4) : F a b c d = F b c d a := by
  unfold F
  rw [rot, neg_sq]

lemma swap2 (a b c d : Vec4) : F a b c d = F a c b d := by
  rw [cycleF, swap1, ← cycleF]

lemma swap3 (a b c d : Vec4) : F a b c d = F a b d c := by
  rw [cycleF, swap2, ← cycleF]

set_option maxHeartbeats 6000000 in
lemma old (s t : SimpCone4) (h : IsSmooth t)
    (a : IsRayGenerator s t.r0) (b : IsRayGenerator s t.r1)
    (c : IsRayGenerator s t.r2) (d : IsRayGenerator s t.r3) : IsSmooth s := by
  have z1 (x y z : Vec4) : F x x y z = 0 := by simp [F, dup]
  have z2 (x y z : Vec4) : F x y y z = 0 := by rw [cycleF, z1]
  have z3 (x y z : Vec4) : F x y z z = 0 := by rw [cycleF, z2]
  have H : F t.r0 t.r1 t.r2 t.r3 = 1 := by
    change coneDet t ^ 2 = 1
    rcases h with h|h <;> rw [h] <;> norm_num
  have K : F s.r0 s.r1 s.r2 s.r3 = 1 := by
    try simp only [swap1, swap2, swap3]
    rcases a with a|a|a|a <;> rcases b with b|b|b|b <;>
      rcases c with c|c|c|c <;> rcases d with d|d|d|d <;>
      simp only [a,b,c,d,swap1,swap2,swap3,z1,z2,z3,zero_ne_one] at H <;>
      exact H
  change coneDet s ^ 2 = 1 at K
  exact sq_eq_one_iff.mp K

lemma nz {s : SimpCone4} (hs : coneDet s ≠ 0) {u : Vec4}
    (hu : IsCrepantPoint s u) : u ≠ vecZero := by
  intro e
  apply hs
  rw [← hu.2, e, show vecZero = vecSmul 0 vecZero from rfl, (rl s).2, zero_mul]

lemma general (s : SimpCone4) (fan : List SimpCone4)
    (hs : IsQFactorial s) (hn : ¬ IsSmooth s) (hr : IsToricCrepantResolution s fan) :
    IsCanonical s ∧ ¬ IsTerminal s := by
  constructor
  · refine ⟨hs.1, ?_⟩
    intro u hu hne
    obtain ⟨t,ht,hu'⟩ := hr.2 u hu
    obtain ⟨h,a,b,c,d⟩ := hr.1 t ht
    obtain ⟨i,j,k,l,hi,hj,hk,hl,rfl⟩ := integral h hu'
    have hp : 1 ≤ i+j+k+l := by
      by_contra! hsmall
      obtain ⟨rfl,rfl,rfl,rfl⟩ : i = 0 ∧ j = 0 ∧ k = 0 ∧ l = 0 := by omega
      exact hne (by simp [comb, vecSmul, vecAdd, vecZero])
    simp only [comb, (rl s).1, (rl s).2, a.2, b.2, c.2, d.2]
    calc
      _ = (i+j+k+l) * (coneDet s * coneDet s) := by ring
      _ ≥ _ := le_mul_of_one_le_left (mul_self_nonneg _) hp
  · intro terminal
    have ray (u : Vec4) (hu : IsCrepantPoint s u) : IsRayGenerator s u := by
      by_contra h
      have hh := terminal.2 u hu.1 (nz hs.1 hu) h
      rw [hu.2] at hh
      exact lt_irrefl _ hh
    have h0 : InCone s vecZero :=
      ⟨1,0,0,0,0,by decide,le_rfl,le_rfl,le_rfl,le_rfl,by simp [vecSmul, vecAdd, vecZero]⟩
    obtain ⟨t,ht,_⟩ := hr.2 _ h0
    obtain ⟨h,a,b,c,d⟩ := hr.1 t ht
    exact hn (old s t h (ray _ a) (ray _ b) (ray _ c) (ray _ d))

def X : Vec4 := ⟨1,0,0,0⟩
def Y : Vec4 := ⟨0,1,0,0⟩
def Z : Vec4 := ⟨0,0,1,0⟩
def U : Vec4 := ⟨0,0,0,1⟩
def Q : Vec4 := ⟨-1,-1,-2,5⟩
def S : SimpCone4 := ⟨X,Y,Z,Q⟩
def A : SimpCone4 := ⟨U,Y,Z,Q⟩
def B : SimpCone4 := ⟨X,U,Z,Q⟩
def C : SimpCone4 := ⟨X,Y,Z,U⟩
def T : SimpCone4 := ⟨X,Y,U,Q⟩

lemma prim : IsQFactorial S ∧ IsQFactorial T := by
  have h (d : ℤ) (hd : 1 < d) (he : d ∣ 1) : False :=
    (not_le_of_gt hd) (Int.le_of_dvd (by decide) he)
  simp only [IsQFactorial, show coneDet S = 5 from rfl, show coneDet T = 2 from rfl]
  simp [IsPrimitive,S,T,X,Y,Z,U,Q,vecZero]
  exact ⟨h, fun d hd he => (h d hd he).elim⟩

lemma isoS : IsIsolatedSingularity S :=
  ⟨by change ¬ ((5 : ℤ) = 1 ∨ 5 = -1); decide,
   ⟨U, by decide +kernel⟩,
   ⟨U, by decide +kernel⟩,
   ⟨⟨0,0,1,-2⟩, by decide +kernel⟩,
   ⟨U, .inl rfl⟩⟩

lemma isoT : IsIsolatedSingularity T :=
  ⟨by change ¬ ((2 : ℤ) = 1 ∨ 2 = -1); decide,
   ⟨Z, .inl rfl⟩, ⟨Z, .inr rfl⟩,
   ⟨⟨0,0,1,-2⟩, .inr rfl⟩, ⟨Z, .inr rfl⟩⟩

lemma heightS (v : Vec4) : reidSum S v = 5*(v.x0+v.x1+v.x2+v.x3) := by
  unfold reidSum cramer0 cramer1 cramer2 cramer3 S X Y Z Q det4 det3 det2
  ring

lemma heightT (v : Vec4) : reidSum T v = 2*(v.x0+v.x1+v.x2+v.x3) := by
  unfold reidSum cramer0 cramer1 cramer2 cramer3 T X Y U Q det4 det3 det2
  ring

lemma bounds (v : Vec4) (h : InCone S v) :
    0 ≤ 5*v.x0+v.x3 ∧ 0 ≤ 5*v.x1+v.x3 ∧ 0 ≤ 5*v.x2+2*v.x3 ∧ 0 ≤ v.x3 := by
  obtain ⟨m,a,b,c,d,hm,ha,hb,hc,hd,e⟩ := h
  simp [vecSmul,vecAdd,S,X,Y,Z,Q] at e
  refine ⟨?_,?_,?_,?_⟩ <;> apply nonneg_of_mul_nonneg_right _ hm <;>
    try simp only [mul_add,mul_left_comm m (5 : ℤ),mul_left_comm m (2 : ℤ)]
  all_goals omega

lemma small (v : Vec4) (h : InCone S v) (hn : v ≠ vecZero)
    (hl : v.x0+v.x1+v.x2+v.x3 ≤ 1) : IsRayGenerator S v ∨ v = U := by
  have H := bounds v h
  have hh : v.x3 ≤ 5 := by omega
  obtain ⟨x,y,z,t⟩ := v
  simp only [IsRayGenerator,S,X,Y,Z,U,Q,vecZero,ne_eq,Vec4.mk.injEq] at *
  obtain ⟨h0,h1,h2,ht⟩ := H
  interval_cases t <;> omega

lemma terminalT : IsTerminal T := by
  refine ⟨prim.2.1, ?_⟩
  intro v h hn hr
  obtain ⟨m,a,b,c,d,hm,ha,hb,hc,hd,e⟩ := h
  simp [vecSmul,vecAdd,T,X,Y,U,Q] at e
  have H : 0 ≤ 2*v.x0-v.x2 ∧ 0 ≤ 2*v.x1-v.x2 ∧ 0 ≤ 2*v.x3+5*v.x2 ∧ 0 ≤ -v.x2 := by
    refine ⟨?_,?_,?_,?_⟩ <;> apply nonneg_of_mul_nonneg_right _ hm <;>
      simp only [mul_add,mul_sub,mul_neg,mul_left_comm m (5 : ℤ),mul_left_comm m (2 : ℤ)] <;> omega
  rw [heightT, show coneDet T = 2 from rfl]
  clear e
  by_contra! hsmall
  have hh : -2 ≤ v.x2 := by omega
  obtain ⟨x,y,z,t⟩ := v
  simp only [IsRayGenerator,T,X,Y,U,Q,vecZero,ne_eq,Vec4.mk.injEq] at *
  obtain ⟨h0,h1,h2,hz⟩ := H
  have : z ≤ 0 := by omega
  interval_cases z <;> omega

lemma cover (v : Vec4) (h : InCone S v) :
    InCone A v ∨ InCone B v ∨ InCone C v ∨ InCone T v := by
  obtain ⟨x,y,z,t⟩ := v
  obtain ⟨hx,hy,hz,ht⟩ := bounds _ h
  simp only at hx hy hz ht
  by_cases a : x ≤ y ∧ 2*x ≤ z ∧ x ≤ 0
  · left
    refine ⟨1,t+5*x,y-x,z-2*x,-x,by decide,by omega,by omega,by omega,by omega,?_⟩
    simp [A,U,Y,Z,Q,vecSmul,vecAdd] <;> omega
  by_cases b : y ≤ x ∧ 2*y ≤ z ∧ y ≤ 0
  · right; left
    refine ⟨1,x-y,t+5*y,z-2*y,-y,by decide,by omega,by omega,by omega,by omega,?_⟩
    simp [B,X,U,Z,Q,vecSmul,vecAdd] <;> omega
  by_cases c : 0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z
  · right; right; left
    refine ⟨1,x,y,z,t,by decide,c.1,c.2.1,c.2.2,ht,?_⟩
    simp [C,X,Y,Z,U,vecSmul,vecAdd]
  right; right; right
  refine ⟨2,2*x-z,2*y-z,2*t+5*z,-z,by decide,by omega,by omega,by omega,by omega,?_⟩
  simp [T,X,Y,U,Q,vecSmul,vecAdd] <;> omega

lemma classify (v : Vec4) (h : IsCrepantPoint S v) : IsRayGenerator S v ∨ v = U := by
  apply small v h.1 (nz prim.1.1 h)
  have e := h.2
  rw [heightS, show coneDet S = 5 from rfl] at e
  omega

lemma obstruction (fan : List SimpCone4) : ¬ IsToricCrepantResolution S fan := by
  intro hr
  have hw : InCone S ⟨0,0,-1,3⟩ :=
    ⟨5,3,3,1,3,by decide,by decide,by decide,by decide,by decide,rfl⟩
  obtain ⟨t,ht,hw'⟩ := hr.2 _ hw
  obtain ⟨hs,h0,h1,h2,h3⟩ := hr.1 t ht
  obtain ⟨i,j,k,l,hi,hj,hk,hl,e⟩ := integral hs hw'
  have aux (v : Vec4) (hv : IsCrepantPoint S v) (n : ℤ) (hn : 0 ≤ n) :
      0 ≤ n*v.x3 ∧ (n*v.x3 ≥ 5 ∨ 0 ≤ n*v.x2) := by
    rcases classify v hv with (rfl|rfl|rfl|rfl)|rfl <;>
      simp [S,X,Y,Z,Q,U] <;> omega
  have a := aux _ h0 i hi
  have b := aux _ h1 j hj
  have c := aux _ h2 k hk
  have d := aux _ h3 l hl
  simp only [comb,vecAdd,vecSmul,Vec4.mk.injEq] at e
  omega

lemma canonicalS : IsCanonical S := by
  refine ⟨prim.1.1, ?_⟩
  intro v hv hn
  rw [heightS, show coneDet S = 5 from rfl]
  by_contra! h
  rcases small v hv hn (by omega) with (rfl|rfl|rfl|rfl)|rfl <;>
    simp [S,X,Y,Z,Q,U] at h

end Toric

open Toric

theorem OMA.solution : type_of% @OMA.S_mo_254310.main := by
  have hu : IsCrepantPoint S U :=
    ⟨⟨5,1,1,2,1,by decide,by decide,by decide,by decide,by decide,rfl⟩,rfl⟩
  have nr : ¬ IsRayGenerator S U := by simp [IsRayGenerator,S,U,X,Y,Z,Q]
  refine ⟨general,S,U,A,B,C,T,prim.1,isoS,canonicalS,?_,hu,nr,
    fun v h n => (classify v h).resolve_left n,obstruction,
    .inl rfl,.inl rfl,.inl rfl,prim.2,isoT,terminalT,cover⟩
  intro h
  have e := h.2 U hu.1 (nz prim.1.1 hu) nr
  rw [hu.2] at e
  exact lt_irrefl _ e
