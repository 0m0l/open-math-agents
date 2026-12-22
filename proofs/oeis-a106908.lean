import OMAStatements.S_oeis_a106908
import Mathlib

-- Credit: @jsnider3

/-!
Infinitely many primes have the form Q(x,y) = 4 x^2 + 3 x y + 4 y^2 (discriminant -55), by a
Euclid-style argument. With x = 55 u^2 + 26 u + 8 and y = 4 u + 1, Q(x,y) = (2 x + 3 u + 1)^2 - 5,
and the Chinese remainder theorem chooses u so that Q(x,y) has no prime factor up to a given bound.
Every prime factor of Q(x,y) is represented by Q or by the principal form a^2 + a b + 14 b^2. If all
were principal, dividing norms down from 4 Q(x,y) = P(4 x + y, y) would force both coordinates to be
even, contradicting y odd. So some prime factor above the bound is represented by Q.
-/

namespace OMAproof

def norm (a b : ℤ) := a^2+a*b+14*b^2
def target (a b : ℤ) := 4*a^2+3*a*b+4*b^2
def middle (a b : ℤ) := 2*a^2+a*b+7*b^2
def classes (p : ℤ) := (∃ u v, p = norm u v) ∨ (∃ u v, p = middle u v) ∨
  ∃ u v, p = target u v

lemma reduced {a b c p x y : ℤ} (ha : 0 < a) (hl : -a ≤ b) (hu : b ≤ a)
    (hc : a ≤ c) (hd : b^2+55=4*a*c) (hp : p=a*x^2+b*x*y+c*y^2) : classes p := by
  have hsq := mul_nonneg (show 0 ≤ a-b by omega) (show 0 ≤ a+b by omega)
  have hle : a ≤ 4 := by nlinarith [mul_nonneg ha.le (sub_nonneg.mpr hc)]
  interval_cases a <;> interval_cases b <;> norm_num at hd <;> try omega
  · obtain rfl : c = 14 := by omega
    left
    exact ⟨-x,y,by unfold norm; rw [hp]; ring⟩
  · obtain rfl : c = 14 := by omega
    left
    exact ⟨x,y,by unfold norm; rw [hp]; ring⟩
  · obtain rfl : c = 7 := by omega
    right; left
    exact ⟨-x,y,by unfold middle; rw [hp]; ring⟩
  · obtain rfl : c = 7 := by omega
    right; left
    exact ⟨x,y,by unfold middle; rw [hp]; ring⟩
  · obtain rfl : c = 4 := by omega
    right; right
    exact ⟨-x,y,by unfold target; rw [hp]; ring⟩
  · obtain rfl : c = 4 := by omega
    right; right
    exact ⟨x,y,hp⟩

lemma reduce_form (a b c p x y : ℤ) (ha : 0<a) (hd : b^2+55=4*a*c)
    (hp : p=a*x^2+b*x*y+c*y^2) : classes p := by
  let q := (b+a)/(2*a)
  let B := b-2*a*q
  let C := c-b*q+a*q^2
  have hd' : B^2+55=4*a*C := by dsimp [B,C]; linear_combination hd
  have hq := Int.emod_add_mul_ediv (b+a) (2*a)
  have h₁ := Int.emod_nonneg (b+a) (show 2*a ≠ 0 by omega)
  have h₂ := Int.emod_lt_of_pos (b+a) (show 0<2*a by omega)
  have hb : -a ≤ B ∧ B ≤ a := by dsimp [B,q]; omega
  have hc : 0 < C := by
    by_contra! hh
    nlinarith [sq_nonneg B, mul_nonpos_of_nonneg_of_nonpos ha.le hh]
  have hv : p = a*(x+q*y)^2+B*(x+q*y)*y+C*y^2 := by dsimp [B,C]; rw [hp]; ring
  by_cases h : a ≤ C
  · exact reduced ha hb.1 hb.2 h hd' hv
  · apply reduce_form C B a p y (x+q*y) hc
    · linarith only [hd']
    · rw [hv]; ring
termination_by a.toNat
decreasing_by change C.toNat < a.toNat; omega

lemma middle_mod_five : ∀ a b z : ZMod 5, z*z = 2*a^2+a*b+7*b^2 → z*z=0 := by decide

lemma principal_or_target {p : ℕ} (hp : p.Prime) (ho : p ≠ 2)
    (hs : IsSquare (5:ZMod p)) (t : ℤ) (ht : (p:ℤ) ∣ norm t 1) :
    (∃ u v, (p:ℤ) = norm u v) ∨ ∃ u v, (p:ℤ) = target u v := by
  obtain ⟨c,hc⟩ := ht
  simp only [norm, mul_one, one_pow, mul_one] at hc
  have H := reduce_form p (2*t+1) c p 1 0 (by exact_mod_cast hp.pos)
    (by nlinarith only [hc]) (by ring)
  rcases H with h|⟨u,v,h⟩|h
  · exact Or.inl h
  · have : Fact p.Prime := ⟨hp⟩
    have : Fact (Nat.Prime 5) := ⟨by decide⟩
    have H5 : IsSquare (p : ZMod 5) := (ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one
      (p:=5) (q:=p) (by decide) ho).mpr (by simpa using hs)
    obtain ⟨z,hz⟩ := H5
    have he := congrArg (fun a : ℤ => (a:ZMod 5)) h
    simp only [middle,Int.cast_natCast,Int.cast_add,Int.cast_mul,Int.cast_ofNat,Int.cast_pow] at he
    have hz0 := middle_mod_five (u:ZMod 5) (v:ZMod 5) z (hz ▸ he)
    have hdiv := (ZMod.natCast_eq_zero_iff p 5).mp (hz.trans hz0)
    have eq := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 5) hp).mp hdiv
    right; exact ⟨1,-1,by rw [← eq]; decide⟩
  · exact Or.inr h


def mx (a b u v : ℤ) := a*u-14*b*v
def my (a b u v : ℤ) := a*v+b*(u+v)

lemma norm_mul (a b u v : ℤ) :
    norm (mx a b u v) (my a b u v) = norm a b * norm u v := by
  unfold norm mx my; ring

lemma choose_factor {p : ℕ} (hp : p.Prime) (a b u v : ℤ) (hn : (p:ℤ) ∣ norm a b)
    (hu : norm u v = p) :
    ∃ U V, norm U V = p ∧ (p:ℤ) ∣ mx a b U V ∧ (p:ℤ) ∣ my a b U V := by
  have P := Nat.prime_iff_prime_int.mp hp
  have he : my a b u v * my a b (u+v) (-v) = b^2*norm u v-v^2*norm a b := by
    unfold my norm; ring
  have H : (p:ℤ) ∣ my a b u v * my a b (u+v) (-v) := by
    rw [he,hu]; exact dvd_sub (dvd_mul_left _ _) (dvd_mul_of_dvd_right hn _)
  obtain ⟨U,V,hU,hV⟩ : ∃ U V, norm U V = p ∧ (p:ℤ) ∣ my a b U V := by
    rcases P.dvd_or_dvd H with h|h
    · exact ⟨u,v,hu,h⟩
    · exact ⟨u+v,-v,by rw [← hu]; unfold norm; ring,h⟩
  refine ⟨U,V,hU,?_,hV⟩
  have he' := norm_mul a b U V
  rw [hU] at he'
  let X := mx a b U V
  let Y := my a b U V
  have hs : (p:ℤ) ∣ X^2 := by
    have h₁ : (p:ℤ) ∣ norm X Y := he' ▸ dvd_mul_left _ _
    have h₂ : (p:ℤ) ∣ X*Y+14*Y^2 := by
      apply dvd_add (dvd_mul_of_dvd_right hV _)
      exact dvd_mul_of_dvd_right (hV.trans (dvd_pow_self _ (by decide : 2 ≠ 0))) _
    exact (dvd_add_left h₂).mp (by simpa [norm,add_assoc] using h₁)
  exact P.dvd_of_dvd_pow hs

lemma descent (n : ℕ) (hn : 0<n)
    (H : ∀ p : ℕ, p.Prime → p ∣ n → ∃ u v, (p:ℤ) = norm u v)
    (a b : ℤ) (he : norm a b = 4*n) : 2 ∣ a ∧ 2 ∣ b := by
  by_cases h : n=1
  · subst n
    have hx : (2*a+b)^2+55*b^2 = 16 := by unfold norm at he; push_cast at he; nlinarith only [he]
    have hb : b=0 := by by_contra h'; nlinarith [sq_nonneg (2*a+b), sq_pos_of_ne_zero h']
    subst b
    simp [norm] at he
    have ha : a = 2 ∨ a = -2 := by
      have hf : (a-2)*(a+2)=0 := by nlinarith
      rcases mul_eq_zero.mp hf with h|h <;> omega
    rcases ha with rfl|rfl <;> decide
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd h
  obtain ⟨u,v,hu⟩ := H p hp hd
  obtain ⟨m,hm⟩ := hd
  have hpz : (0:ℤ)<p := by exact_mod_cast hp.pos
  have hnm : (n:ℤ) = p*m := by exact_mod_cast hm
  obtain ⟨U,V,hU,⟨s,hs⟩,⟨t,ht⟩⟩ := choose_factor hp a b u v (by
    rw [he,hnm]; exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _) hu.symm
  have hnq : norm s t = 4*m := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hpz.ne' : (p:ℤ)^2 ≠ 0)
    have hh := norm_mul a b U V
    rw [hs,ht,hU,he,hnm] at hh
    unfold norm at hh ⊢; linear_combination hh
  have hm0 : 0 < m := by by_contra! hm'; simp_all
  obtain ⟨hse,hte⟩ := descent m hm0 (fun q hq hqm => H q hq (hqm.trans (hm ▸ dvd_mul_left _ _))) s t hnq
  have recoverX : a = mx s t (U+V) (-V) := by
    apply mul_left_cancel₀ hpz.ne'
    calc
      (p:ℤ)*a = mx (mx a b U V) (my a b U V) (U+V) (-V) := by rw [← hU]; unfold mx my norm; ring
      _ = _ := by rw [hs,ht]; unfold mx; ring
  have recoverY : b = my s t (U+V) (-V) := by
    apply mul_left_cancel₀ hpz.ne'
    calc
      (p:ℤ)*b = my (mx a b U V) (my a b U V) (U+V) (-V) := by rw [← hU]; unfold mx my norm; ring
      _ = _ := by rw [hs,ht]; unfold my; ring
  rw [recoverX,recoverY]
  refine ⟨dvd_sub (dvd_mul_of_dvd_left hse _) ?_, dvd_add (dvd_mul_of_dvd_left hse _) (dvd_mul_of_dvd_left hte _)⟩
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hte _) _
termination_by n
decreasing_by have := hp.one_lt; nlinarith


def X {R : Type*} [CommSemiring R] (u : R) := 55*u^2+26*u+8
def Y {R : Type*} [CommSemiring R] (u : R) := 4*u+1
def value {R : Type*} [CommSemiring R] (u : R) := 4*(X u)^2+3*(X u)*(Y u)+4*(Y u)^2

lemma cast_value (u p : ℕ) : ((value u : ℕ) : ZMod p) = value (u : ZMod p) := by
  simp [value,X,Y]

lemma avoid (K : ℕ) : ∃ u : ℕ, ∀ p : ℕ, p.Prime → p ∣ value u → K < p := by
  let r (p : ℕ) := if p ∣ 33119 then 3 else 1
  let S := K.primesLE
  have hn : ∀ p ∈ S, p ≠ 0 := fun _ hp => (Nat.prime_of_mem_primesLE hp).ne_zero
  have hpair : Set.Pairwise (S : Set ℕ) (Function.onFun Nat.Coprime id) :=
    fun _ hp _ hq h => (Nat.coprime_primes (Nat.prime_of_mem_primesLE hp) (Nat.prime_of_mem_primesLE hq)).mpr h
  let u := Nat.chineseRemainderOfFinset r id S hn hpair
  refine ⟨u.val,fun p hp hd => ?_⟩
  by_contra! h
  have hm : p ∈ S := Nat.mem_primesLE.mpr ⟨h,hp⟩
  have he := (ZMod.natCast_eq_natCast_iff _ _ p).mpr (u.property p hm)
  have hz := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  rw [cast_value,he,← cast_value] at hz
  have hh := (ZMod.natCast_eq_zero_iff _ _).mp hz
  by_cases h₁ : p ∣ 33119
  · rw [show r p = 3 by simp [r,h₁]] at hh
    change p ∣ 1373579 at hh
    exact hp.not_dvd_one ((Nat.dvd_gcd h₁ hh) : p ∣ Nat.gcd 33119 1373579)
  · rw [show r p = 1 by simp [r,h₁]] at hh
    exact h₁ hh

lemma factors {p u : ℕ} (hp : p.Prime) (hlarge : 79 < p) (h : p ∣ value u) :
    (∃ s t, (p:ℤ) = norm s t) ∨ ∃ s t, (p:ℤ) = target s t := by
  have : Fact p.Prime := ⟨hp⟩
  let w : ZMod p := u
  let A := 4*X w+Y w
  let B := Y w
  have hv : value w = 0 := by
    rw [← cast_value]; exact (ZMod.natCast_eq_zero_iff _ _).mpr h
  have hcon : A^2 + A*B+14*B^2 = 0 := by
    dsimp [A,B]; unfold value at hv; linear_combination 4*hv
  have hsq : (2*X w+3*w+1)^2 = 5 := by
    unfold value X Y at hv
    unfold X; linear_combination hv
  have hB : B ≠ 0 := by
    intro hB
    have hA : A=0 := by rw [hB] at hcon; simpa using hcon
    have h79 : (79:ZMod p)=0 := by
      have e : 4*A=79+55*B^2-2*B := by dsimp [A,B,X,Y]; ring
      rw [hA,hB] at e; simpa using e.symm
    have hd : p ∣ 79 := (ZMod.natCast_eq_zero_iff 79 p).mp h79
    exact (Nat.le_of_dvd (by decide) hd).not_gt hlarge
  obtain ⟨t,ht⟩ := ZMod.intCast_surjective (A/B)
  apply principal_or_target hp (by omega) ⟨2*X w+3*w+1,by simpa [pow_two] using hsq.symm⟩ t
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  simp only [norm,Int.cast_add,Int.cast_mul,Int.cast_pow,Int.cast_one,Int.cast_ofNat,ht]
  field_simp
  linear_combination hcon

end OMAproof

open OMAproof

theorem OMA.solution : type_of% @OMA.S_oeis_a106908.main := by
  apply Set.infinite_iff_exists_gt.mpr
  intro K
  obtain ⟨u,h⟩ := avoid (max K 79)
  by_contra! hf
  have hall : ∀ p : ℕ, p.Prime → p ∣ value u → ∃ s t, (p:ℤ) = norm s t := by
    intro p hp hd
    have hgt := h p hp hd
    rcases factors hp (by omega) hd with H|H
    · exact H
    · have hm : p ∈ {p : ℕ | p.Prime ∧ ∃ x y : ℤ, (p:ℤ) = 4*x^2+3*x*y+4*y^2} := ⟨hp,H⟩
      exact False.elim ((not_lt.mpr (hf p hm)) (by omega))
  have hn : 0 < value u := by unfold value X Y; positivity
  have hnorm : norm (4*X (u:ℤ)+Y (u:ℤ)) (Y (u:ℤ)) = 4*((value u:ℕ):ℤ) := by
    simp only [value,X,Y,OMAproof.norm,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one]
    ring
  have hab := (descent _ hn hall _ _ hnorm).2
  unfold Y at hab
  omega
