import OMAReductions.R_oeis_a005259_R2_H3_R2

open Polynomial
open scoped BigOperators
namespace AperyBase

noncomputable def ap (R : Type*) [CommSemiring R] (n : ℕ) : R[X] :=
  ∑ k ∈ Finset.range (n+1), monomial k (((n.choose k : R)*((n+k).choose k : R))^2)

theorem ap_coeff {R : Type*} [CommSemiring R] (n k : ℕ) :
    (ap R n).coeff k = (((n.choose k : R)*((n+k).choose k : R))^2) := by
  classical
  rw [ap,finsetSum_coeff]
  simp_rw [coeff_monomial]
  by_cases h : k ≤ n
  · simp [h,Finset.mem_range]
  · simp [Nat.choose_eq_zero_of_lt (lt_of_not_ge h),Finset.mem_range,show ¬k<n+1 by omega]

theorem ap_map {R S : Type*} [CommSemiring R] [CommSemiring S] (f : R →+* S) (n : ℕ) :
    (ap R n).map f = ap S n := by
  ext k
  simp [coeff_map,ap_coeff]


theorem ap_primitive (n : ℕ) : (ap ℤ n).IsPrimitive := by
  apply isPrimitive_iff_isUnit_of_C_dvd.mpr
  intro c h
  apply isUnit_iff_dvd_one.mpr
  simpa [ap_coeff] using (C_dvd_iff_dvd_coeff c _).mp h 0

theorem ap_deg (n : ℕ) : (ap ℤ n).natDegree = n := by
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · exact natDegree_le_iff_coeff_eq_zero.mpr (fun k hk => by simp [ap_coeff,Nat.choose_eq_zero_of_lt hk])
  · rw [ap_coeff]
    have h := Nat.choose_pos (show n≤n+n by omega)
    rw [Nat.choose_self,Nat.cast_one,one_mul]
    exact pow_ne_zero _ (by exact_mod_cast h.ne')



end AperyBase

open Polynomial
namespace AperyFinite

theorem rabin {p n : ℕ} [hp : Fact p.Prime] (f : (ZMod p)[X]) (hd : f.natDegree = n) (hn : 0 < n)
    (last : f ∣ X^(p^n)-X)
    (tests : ∀ d, 0 < d → d < n → d ∣ n → IsCoprime f (X^(p^d)-X)) : Irreducible f := by
  have hpos : 0 < f.natDegree := hd ▸ hn
  have hf : f ≠ 0 := by intro h; simp [h] at hpos
  obtain ⟨g,_,hg,hgf⟩ := exists_monic_irreducible_factor f (not_isUnit_of_natDegree_pos f hpos)
  have hc : Nat.card (ZMod p) = p := Nat.card_zmod p
  have hdn : g.natDegree ∣ n := hg.natDegree_dvd_of_dvd_X_pow_card_pow_sub_X (by simpa [hc] using hgf.trans last)
  have hge : n ≤ g.natDegree := by
    by_contra! small
    have h := tests _ hg.natDegree_pos small hdn
    have hdvd := (hg.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X (n := g.natDegree)).mp (dvd_refl _)
    rw [hc] at hdvd
    exact hg.not_isUnit (h.isUnit_of_dvd' hgf hdvd)
  exact (associated_of_dvd_of_natDegree_le hgf hf (hd ▸ hge)).irreducible hg

theorem primitive_of_reduction (p : ℕ) [Fact p.Prime] (f : ℤ[X]) (prim : f.IsPrimitive)
    (hd : (f.map (Int.castRingHom (ZMod p))).natDegree = f.natDegree)
    (hi : Irreducible (f.map (Int.castRingHom (ZMod p)))) : Irreducible f := by
  let π := Int.castRingHom (ZMod p)
  have factorUnit (u : ℤ[X]) (hu : u ∣ f) (deg : u.natDegree = 0) : IsUnit u := by
    have eq := eq_C_of_natDegree_eq_zero deg
    rw [eq] at hu ⊢
    exact isUnit_C.mpr ((isPrimitive_iff_isUnit_of_C_dvd.mp prim) _ hu)
  refine ⟨fun h => hi.not_isUnit (h.map (Polynomial.mapRingHom π)), ?_⟩
  intro a b hab
  have hmap : f.map π = a.map π * b.map π := by rw [hab,Polynomial.map_mul]
  have hprod : a.map π * b.map π ≠ 0 := hmap ▸ hi.ne_zero
  obtain ⟨ha,hb⟩ := mul_ne_zero_iff.mp hprod
  have ha' : a ≠ 0 := by rintro rfl; simp at ha
  have hb' : b ≠ 0 := by rintro rfl; simp at hb
  change (f.map π).natDegree = f.natDegree at hd
  rw [hmap,hab,natDegree_mul ha hb,natDegree_mul ha' hb'] at hd
  have da := natDegree_map_le (f := π) (p := a)
  have db := natDegree_map_le (f := π) (p := b)
  rcases hi.isUnit_or_isUnit hmap with u|u
  · left
    apply factorUnit a (hab ▸ dvd_mul_right ..)
    have h := natDegree_eq_zero_of_isUnit u
    omega
  · right
    apply factorUnit b (hab ▸ dvd_mul_left ..)
    have h := natDegree_eq_zero_of_isUnit u
    omega

end AperyFinite

open Polynomial
namespace AperyFinite

variable {R : Type*} [CommRing R]

noncomputable def dense : List R → R[X]
  | [] => 0
  | a :: l => C a + X * dense l

def plus : List R → List R → List R
  | [], y => y
  | x, [] => x
  | a::x,b::y => (a+b)::plus x y

theorem dense_plus (a b : List R) : dense (plus a b) = dense a + dense b := by
  induction a generalizing b with
  | nil => simp [plus,dense]
  | cons x a ih =>
    cases b with
    | nil => simp [plus,dense]
    | cons y b => simp only [plus,dense,map_add,ih]; ring

theorem dense_scale (a : R) (l : List R) : dense (l.map (a*·)) = C a * dense l := by
  induction l with
  | nil => simp [dense]
  | cons x l ih => simp only [List.map_cons,dense,map_mul,ih]; ring

theorem firstState (f : List R) : (AdjoinRoot.root (dense f))^0 = AdjoinRoot.mk (dense f) (dense [1]) := by simp [dense]

theorem congruent (f r : List R) (m : ℕ)
    (h : (AdjoinRoot.root (dense f))^m = AdjoinRoot.mk (dense f) (dense r)) :
    dense f ∣ X^m - dense r := by
  apply AdjoinRoot.mk_eq_zero.mp
  rw [map_sub,map_pow,sub_eq_zero]
  exact h

theorem transfer_coprime {F G V : R[X]} (h : F ∣ G - V) (c : IsCoprime F (V-X)) :
    IsCoprime F (G-X) := by
  obtain ⟨k,hk⟩ := h
  obtain ⟨a,b,he⟩ := c
  refine ⟨a-b*k,b,?_⟩
  linear_combination he + b*hk

end AperyFinite

open Polynomial
namespace AperyFinite
section
variable {p : ℕ}
private abbrev Vec (p : ℕ) := List (ZMod p)
private noncomputable abbrev mk (f : Vec p) := AdjoinRoot.mk (dense f)
private noncomputable abbrev root (f : Vec p) := AdjoinRoot.root (dense f)

def columnsOK (f : Vec p) (i : ℕ) : List (Vec p) → Prop
  | [] => True
  | c::cs => mk f (dense c) = root f^(p*i) ∧ columnsOK f (i+1) cs

def action : List (Vec p) → Vec p → Vec p
  | [], _ => []
  | _, [] => []
  | c::cs, a::s => plus (c.map (a*·)) (action cs s)

theorem action_sound [Fact p.Prime] (f : Vec p) (cs : List (Vec p)) (s : Vec p) (i : ℕ)
    (hcs : columnsOK f i cs) (hl : s.length ≤ cs.length) :
    mk f (dense (action cs s)) = root f^(p*i) * (mk f (dense s))^p := by
  induction cs generalizing s i with
  | nil =>
    have hs : s=[] := List.length_eq_zero_iff.mp (by simpa using hl)
    simp [hs,action,dense,zero_pow (Fact.out : p.Prime).ne_zero]
  | cons c cs ih =>
    cases s with
    | nil => simp [action,dense,zero_pow (Fact.out : p.Prime).ne_zero]
    | cons a s =>
      have ⟨hc,ht⟩ := hcs
      have hlen : s.length ≤ cs.length := by simpa using hl
      have hsum : (dense (a::s))^p = C a + X^p*(dense s)^p := by
        rw [dense, add_pow_char, mul_pow, ← map_pow,ZMod.pow_card]
      rw [action,dense_plus,dense_scale,map_add,map_mul,hc,ih s (i+1) ht hlen,
        ← map_pow (mk f) (dense (a::s)) p,hsum,map_add,map_mul,map_pow,map_pow]
      change _ = _ * ((mk f) (C a) + root f ^ p * ((mk f) (dense s)) ^ p)
      rw [Nat.mul_succ,pow_add]
      ring


end
end AperyFinite

open Polynomial
namespace AperyFinite

theorem coeff_dense {R : Type*} [CommRing R] (l : List R) (k : ℕ) :
    (dense l).coeff k = l[k]?.getD 0 := by
  induction l generalizing k with
  | nil => simp [dense]
  | cons a l ih =>
    cases k with
    | zero => simp [dense]
    | succ k => simp [dense,coeff_X_mul, ih]

def aperyData (p n : ℕ) : List (ZMod p) :=
  (List.range (n+1)).map fun k =>
    ((Nat.fast_choose n k * Nat.fast_choose (n+k) k : ℕ) : ZMod p)^2

theorem dense_aperyData (p n : ℕ) : dense (aperyData p n) = AperyBase.ap (ZMod p) n := by
  ext k
  rw [coeff_dense, AperyBase.ap_coeff]
  have hl : (aperyData p n).length = n+1 := by simp [aperyData]
  by_cases hk : k < n+1
  · rw [List.getElem?_eq_getElem (by rwa [hl] : k < (aperyData p n).length)]
    simp [aperyData,← Nat.choose_eq_fast_choose]
  · have hkn : n < k := by omega
    rw [List.getElem?_eq_none (by rw [hl]; omega : (aperyData p n).length ≤ k)]
    simp [Nat.choose_eq_zero_of_lt hkn]
theorem apery_of_rabin (p n : ℕ) [Fact p.Prime] (f : List (ZMod p))
    (hn : 0 < n) (data : f = aperyData p n) (lc : f[n]?.getD 0 ≠ 0)
    (last : dense f ∣ X^(p^n)-X)
    (tests : ∀ d, 0 < d → d < n → d ∣ n → IsCoprime (dense f) (X^(p^d)-X)) :
    Irreducible (OMA.S_oeis_a005259.aperyPoly n) := by
  have eqf : dense f = (AperyBase.ap ℤ n).map (Int.castRingHom (ZMod p)) := by
    rw [data,dense_aperyData,AperyBase.ap_map]
  have hi : n ≤ (dense f).natDegree :=
    le_natDegree_of_ne_zero (by rwa [coeff_dense])
  have lo : (dense f).natDegree ≤ n := by
    rw [eqf]
    calc
      _ ≤ (AperyBase.ap ℤ n).natDegree := natDegree_map_le
      _ = n := AperyBase.ap_deg n
  have deg := Nat.le_antisymm lo hi
  have modIrred := rabin (dense f) deg hn last tests
  rw [eqf] at modIrred deg
  have integral := primitive_of_reduction p (AperyBase.ap ℤ n) (AperyBase.ap_primitive n)
    (deg.trans (AperyBase.ap_deg n).symm) modIrred
  have rational := (IsPrimitive.Int.irreducible_iff_irreducible_map_cast (AperyBase.ap_primitive n)).mp integral
  rw [AperyBase.ap_map] at rational
  simpa only [OMA.S_oeis_a005259.aperyPoly,AperyBase.ap,C_mul_X_pow_eq_monomial,mul_pow] using rational

end AperyFinite

open Polynomial
namespace AperyFinite

noncomputable def frobeniusDifference (p d : ℕ) : (ZMod p)[X] :=
  X^(p^d)-X

theorem terminal (p d : ℕ) (f r : List (ZMod p))
    (h : AdjoinRoot.root (dense f)^(p^d) = AdjoinRoot.mk (dense f) (dense r)) (hr : dense r = X) :
    dense f ∣ frobeniusDifference p d := by
  rw [frobeniusDifference]
  have hc := congruent f r (p^d) h
  simpa only [hr] using hc

theorem apery_of_checks (p n : ℕ) [Fact p.Prime] (f : List (ZMod p))
    (hn : 0 < n) (data : f = aperyData p n) (lc : f[n]?.getD 0 ≠ 0)
    (last : dense f ∣ frobeniusDifference p n)
    (tests : ∀ d, 0 < d → d < n → d ∣ n → IsCoprime (dense f) (frobeniusDifference p d)) :
    Irreducible (OMA.S_oeis_a005259.aperyPoly n) := by
  apply apery_of_rabin p n f hn data lc
  · simpa only [frobeniusDifference] using last
  · simpa only [frobeniusDifference] using tests

end AperyFinite

open Polynomial
namespace AperyFinite.Packed
private def base : ℕ := 281474976710656

private def digit (b : ℕ) : ℕ → ℕ → ℕ
  | 0, x => x % b
  | i+1, x => digit b i (x/b)

private theorem eval_split (x : ℕ) (P : ℕ[X]) : P.eval x = x * P.divX.eval x + P.coeff 0 := by
  simpa using congrArg (Polynomial.eval x) (X_mul_divX_add P).symm

private theorem digit_eq (P : ℕ[X]) (b : ℕ) (hb : 0 < b) (h : P.eval 1 < b) (i : ℕ) :
    digit b i (P.eval b) = P.coeff i := by
  induction i generalizing P with
  | zero =>
    have h0 := eval_split 1 P
    simp only [one_mul] at h0
    have hlt : P.coeff 0 < b := by omega
    rw [digit,eval_split b P, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hlt]
  | succ i ih =>
    have h0 := eval_split 1 P
    simp only [one_mul] at h0
    have hl : P.divX.eval 1 < b := by omega
    have hc : P.coeff 0 < b := by omega
    have he : P.eval b / b = P.divX.eval b := by
      rw [eval_split b P, Nat.add_comm, Nat.add_mul_div_left _ _ hb, Nat.div_eq_of_lt hc, zero_add]
    rw [digit,he,ih P.divX hl,coeff_divX]

private def same (p b : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, a, z => decide (a=z)
  | k+1, a, z => decide ((a%b)%p=(z%b)%p) && same p b k (a/b) (z/b)

private theorem same_sound (p b k a z : ℕ) (h : same p b k a z = true) (i : ℕ) :
    digit b i a % p = digit b i z % p := by
  induction k generalizing a z i with
  | zero =>
    have he : a=z := of_decide_eq_true h
    rw [he]
  | succ k ih =>
    rw [same,Bool.and_eq_true] at h
    cases i with
    | zero => exact of_decide_eq_true h.1
    | succ i => exact ih _ _ h.2 i

inductive Expr (p : ℕ) where
  | vec (v : List (ZMod p))
  | num (a : ℕ)
  | plus (a b : Expr p)
  | times (a b : Expr p)

private noncomputable def natPoly {p : ℕ} : List (ZMod p) → ℕ[X]
  | [] => 0
  | a::s => C a.val + X * natPoly s

private def horner {p : ℕ} (x : ℕ) : List (ZMod p) → ℕ
  | [] => 0
  | a::s => a.val + x * horner x s

private theorem natEval {p : ℕ} (x : ℕ) (s : List (ZMod p)) :
    (natPoly s).eval x = horner x s := by
  induction s with
  | nil => simp [natPoly,horner]
  | cons a s ih => simp [natPoly,horner,ih]

private noncomputable def model {p : ℕ} : Expr p → ℕ[X]
  | .vec v => natPoly v
  | .num a => C a
  | .plus a b => model a + model b
  | .times a b => model a * model b

private def value {p : ℕ} (x : ℕ) : Expr p → ℕ
  | .vec v => horner x v
  | .num a => a
  | .plus a b => value x a + value x b
  | .times a b => value x a * value x b

private theorem exprVal {p : ℕ} (x : ℕ) (s : Expr p) : (model s).eval x = value x s := by
  induction s <;> simp_all [model,value,natEval]

noncomputable def interpret {p : ℕ} : Expr p → (ZMod p)[X]
  | .vec v => dense v
  | .num a => C (a : ZMod p)
  | .plus a b => interpret a + interpret b
  | .times a b => interpret a * interpret b

private theorem natPoly_map {p : ℕ} [NeZero p] (s : List (ZMod p)) :
    (natPoly s).map (Nat.castRingHom (ZMod p)) = dense s := by
  induction s with
  | nil => simp [natPoly,dense]
  | cons a s ih =>
    have ha : (Nat.castRingHom (ZMod p)) a.val = a := ZMod.natCast_zmod_val a
    simp only [natPoly,dense,Polynomial.map_add,map_C,Polynomial.map_mul,map_X,ih,ha]

private theorem model_map {p : ℕ} [NeZero p] (s : Expr p) :
    (model s).map (Nat.castRingHom (ZMod p)) = interpret s := by
  induction s <;> simp_all [model,interpret,natPoly_map]

def check {p : ℕ} (k : ℕ) (a z : Expr p) : Bool :=
  decide (value 1 a < base) && decide (value 1 z < base) &&
    same p base k (value base a) (value base z)

theorem sound {p : ℕ} [NeZero p] (k : ℕ) (a z : Expr p) (h : check k a z = true) :
    interpret a = interpret z := by
  rw [check,Bool.and_eq_true,Bool.and_eq_true] at h
  have ha : (model a).eval 1 < base := by simpa only [exprVal] using of_decide_eq_true h.1.1
  have hz : (model z).eval 1 < base := by simpa only [exprVal] using of_decide_eq_true h.1.2
  rw [←model_map,←model_map]
  ext i
  rw [coeff_map,coeff_map]
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mpr
  have he := same_sound p base k _ _ h.2 i
  rwa [←exprVal,←exprVal,digit_eq _ _ (by decide) ha,digit_eq _ _ (by decide) hz] at he

end AperyFinite.Packed

open Polynomial
namespace AperyFinite.Packed
variable {p : ℕ} [Fact p.Prime]
private abbrev V (p : ℕ) := List (ZMod p)
private noncomputable abbrev E (f s : V p) := AdjoinRoot.mk (dense f) (dense s)
private noncomputable abbrev A (f : V p) := AdjoinRoot.root (dense f)
open AperyFinite.Packed.Expr

private def columnTest (f c c1 r k : V p) : Bool :=
  check (2*f.length+4) (Expr.times (vec c) (vec c1)) (Expr.plus (Expr.times (vec f) (vec k)) (vec r))

theorem column (f c c1 r k : V p) (i : ℕ)
    (prev : E f c = A f^(p*i)) (first : E f c1 = A f^p)
    (cert : columnTest f c c1 r k = true) : E f r = A f^(p*(i+1)) := by
  have eq := sound _ _ _ cert
  change dense c * dense c1 = dense f * dense k + dense r at eq
  have h := congrArg (AdjoinRoot.mk (dense f)) eq
  simp only [map_mul,map_add,AdjoinRoot.mk_self,zero_mul,zero_add] at h
  change E f c * E f c1 = E f r at h
  rw [←h,prev,first,Nat.mul_succ,pow_add]

private def bitTest (f s r k : V p) (b : Bool) : Bool :=
  let prod := Expr.times (vec s) (vec s)
  check (2*f.length+4) (if b then Expr.times (vec [0,1]) prod else prod)
    (Expr.plus (Expr.times (vec f) (vec k)) (vec r))

theorem step (f s r k : V p) (b : Bool) (m : ℕ)
    (start : A f^m = E f s) (cert : bitTest f s r k b = true) :
    A f^(2*m+b.toNat) = E f r := by
  have eq := sound _ _ _ cert
  have h := congrArg (AdjoinRoot.mk (dense f)) eq
  cases b <;> simp only [Bool.false_eq_true,if_false,if_true,interpret,dense,map_zero,map_one,
    zero_add,add_zero,mul_zero,mul_one,map_mul,map_add,AdjoinRoot.mk_self,zero_mul,AdjoinRoot.mk_X] at h
  · change E f s * E f s = E f r at h
    rw [Bool.toNat_false,add_zero,Nat.mul_comm 2 m,pow_mul,start,pow_two,h]
  · change A f * (E f s * E f s) = E f r at h
    rw [Bool.toNat_true,pow_succ,Nat.mul_comm 2 m,pow_mul,start,pow_two,mul_comm,h]

private def dot : List (V p) → V p → Expr p
  | [], _ => num 0
  | _, [] => num 0
  | c::cs,a::s => Expr.plus (Expr.times (num a.val) (vec c)) (dot cs s)

private theorem dot_model (cs : List (V p)) (s : V p) :
    interpret (dot cs s) = dense (action cs s) := by
  induction cs generalizing s with
  | nil => simp [dot,interpret,action,dense]
  | cons c cs ih =>
    cases s with
    | nil => simp [dot,interpret,action,dense]
    | cons a s => simp only [dot,interpret,action,dense_plus,dense_scale,ih,ZMod.natCast_zmod_val]

private def rowTest (cs : List (V p)) (s r : V p) : Bool :=
  check (cs.length+4) (dot cs s) (vec r)

theorem row (f s r : V p) (cs : List (V p)) (i : ℕ) (hc : columnsOK f 0 cs)
    (hl : s.length ≤ cs.length) (start : A f^(p^i) = E f s)
    (cert : rowTest cs s r = true) : A f^(p^(i+1)) = E f r := by
  have eq := sound _ _ _ cert
  change interpret (dot cs s) = dense r at eq
  rw [dot_model] at eq
  change _ = AdjoinRoot.mk (dense f) (dense r)
  rw [←eq,action_sound f cs s 0 hc hl,Nat.mul_zero,pow_zero,one_mul]
  change A f^(p^(i+1)) = (E f s)^p
  rw [←start,pow_succ,pow_mul]

private def bezoutTest (f r u v : V p) : Bool :=
  check (2*f.length+4) (Expr.plus (Expr.times (vec u) (vec f)) (Expr.times (vec v) (Expr.plus (vec r) (vec [0,-1])))) (num 1)

theorem coprime (d : ℕ) (f r u v : V p) (h : A f^(p^d) = E f r)
    (hb : bezoutTest f r u v = true) : IsCoprime (dense f) (frobeniusDifference p d) := by
  have eq := sound _ _ _ hb
  simp only [interpret,dense,map_zero,map_neg,map_one,mul_zero,add_zero,zero_add,mul_neg,mul_one,Nat.cast_one] at eq
  rw [frobeniusDifference]
  apply transfer_coprime (congruent f r (p^d) h)
  exact ⟨dense u,dense v, by simpa only [sub_eq_add_neg] using eq⟩

end AperyFinite.Packed

open Polynomial
namespace AperyExceptional

private def B (n k : ℕ) : ℕ := n.choose k * (n+k).choose k

private def next (n k b : ℕ) : ℕ := b*(n-k)*(n+k+1)/(k+1)^2

private theorem update (n k : ℕ) : next n k (B n k) = B n (k+1) := by
  have eq : B n (k+1)*(k+1)^2 = B n k*(n-k)*(n+k+1) := by
    unfold B
    calc
      _ = (n.choose (k+1)*(k+1)) * (((n+k+1).choose (k+1))*(k+1)) := by
        rw [show n+(k+1)=n+k+1 by omega]; ring
      _ = _ := by rw [Nat.choose_succ_right_eq, ← Nat.add_one_mul_choose_eq]; ring
  rw [next,←eq,Nat.mul_div_cancel _ (by positivity)]

private def horner {R : Type*} [CommSemiring R] (n : ℕ) (x : R) :
    ℕ → ℕ → ℕ → R
  | 0, _, _ => 0
  | l+1, k, b => (b:R)^2 + x*horner n x l (k+1) (next n k b)

private theorem horner_spec {R : Type*} [CommSemiring R] (n : ℕ) (x : R) (l k : ℕ) :
    horner n x l k (B n k) = ∑ i ∈ Finset.range l, (B n (k+i):R)^2 * x^i := by
  induction l generalizing k with
  | zero => simp [horner]
  | succ l ih =>
    rw [horner, update, ih, Finset.mul_sum, Finset.sum_range_succ']
    simp only [Nat.add_zero, pow_zero, mul_one]
    rw [add_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [show k+1+i=k+(i+1) by omega, pow_succ]
    ring

theorem eval_fast {R : Type*} [CommSemiring R] (n : ℕ) (x : R) :
    (AperyBase.ap R n).eval x = horner n x (n+1) 0 1 := by
  have h := horner_spec n x (n+1) 0
  simp only [B, Nat.choose_zero_right, Nat.mul_one, Nat.zero_add, Nat.cast_mul] at h
  rw [h]
  simp [AperyBase.ap, eval_finsetSum, eval_monomial]

end AperyExceptional

open Polynomial
namespace AperyShifted
open AperyBase

private abbrev residueCheck (p n r : ℕ) := ∀ i : Fin (n+1),
    (((Nat.fast_choose n i : ZMod p)*(Nat.fast_choose (n+i) i : ZMod p))^2) =
      16*((-(r : ZMod p))^(n-i)*(Nat.fast_choose n i : ZMod p))

private theorem residue {p n r : ℕ} (ok : residueCheck p n r) :
    ap (ZMod p) n = C 16*(X-C (r : ZMod p))^n := by
  ext i
  rw [ap_coeff, coeff_C_mul, sub_eq_add_neg, ← map_neg, coeff_X_add_C_pow]
  by_cases hi : i<n+1
  · simpa only [Nat.choose_eq_fast_choose] using ok ⟨i,hi⟩
  · simp [Nat.choose_eq_zero_of_lt (show n < i by omega)]

private theorem shifted {p n r : ℕ} (hp : p.Prime) (hn : 0 < n) (unit : (16:ZMod p) ≠ 0)
    (ok : residueCheck p n r) (obstruction : (ap (ZMod (p^2)) n).eval (r : ZMod (p^2)) ≠ 0) :
    Irreducible (OMA.S_oeis_a005259.aperyPoly n) := by
  let : Fact p.Prime := ⟨hp⟩
  let L : (ZMod p)[X] := X-C (r : ZMod p)
  have lm : L.Monic := monic_X_sub_C _
  have seed : ap (ZMod p) n = C 16*L^n := residue ok
  have deg : (ap (ZMod p) n).natDegree = n := by
    rw [seed,natDegree_C_mul unit,natDegree_pow,show L.natDegree=1 from natDegree_X_sub_C _,Nat.mul_one]
  have lc : algebraMap ℤ (ZMod p) (ap ℤ n).leadingCoeff = (16:ZMod p) := by
    rw [← coeff_natDegree,ap_deg,← coeff_map,ap_map]
    calc
      _ = (ap (ZMod p) n).leadingCoeff := (congrArg (ap (ZMod p) n).coeff deg.symm).trans coeff_natDegree
      _ = _ := by rw [seed,leadingCoeff_mul,leadingCoeff_C,(lm.pow _).leadingCoeff,mul_one]
  have hf : Irreducible (ap ℤ n) := by
    apply generalizedEisenstein (K:=ZMod p) (q:=X-C (r:ℤ)) (p:=n)
    · simpa using irreducible_X_sub_C (r:ZMod p)
    · exact monic_X_sub_C _
    · exact ap_primitive _
    · rw [ap_deg]; exact hn
    · exact lc ▸ unit
    · rw [ap_map,lc,Polynomial.map_sub,map_X,map_C]
      simpa only [L,eq_intCast,Int.cast_natCast] using seed
    · rw [modByMonic_X_sub_C_eq_C_eval,map_C,ne_eq,C_eq_zero,Ideal.Quotient.eq_zero_iff_mem]
      change (ap ℤ n).eval (r:ℤ) ∉ RingHom.ker (Int.castRingHom (ZMod p)) ^ 2
      rw [ZMod.ker_intCastRingHom,Ideal.span_singleton_pow,Ideal.mem_span_singleton]
      intro hd
      have hz : (((ap ℤ n).eval (r:ℤ):ℤ):ZMod (p^2)) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (by exact_mod_cast hd)
      have e := eval_map_apply (p:=ap ℤ n) (Int.castRingHom (ZMod (p^2))) (r:ℤ)
      rw [ap_map] at e
      apply obstruction
      simpa only [eq_intCast,Int.cast_natCast] using e.trans hz
  have h := (IsPrimitive.Int.irreducible_iff_irreducible_map_cast (ap_primitive n)).mp hf
  rw [ap_map] at h
  simpa only [OMA.S_oeis_a005259.aperyPoly,ap,C_mul_X_pow_eq_monomial,mul_pow] using h

set_option maxRecDepth 5000 in
theorem case24 : Irreducible (OMA.S_oeis_a005259.aperyPoly 24) := by
  apply shifted (p:=23) (r:=17) (by decide) (by decide) (by decide) (by decide +kernel)
  rw [AperyExceptional.eval_fast]
  decide +kernel

set_option maxRecDepth 5000 in
theorem case48 : Irreducible (OMA.S_oeis_a005259.aperyPoly 48) := by
  apply shifted (p:=47) (r:=35) (by decide) (by decide) (by decide) (by decide +kernel)
  rw [AperyExceptional.eval_fast]
  decide +kernel

end AperyShifted

open Polynomial
open AperyFinite

open Polynomial
open AperyFinite
namespace AperyMatrix51

private instance : Fact (Nat.Prime 383) := ⟨by norm_num⟩
private abbrev V := List (ZMod 383)
private def f : V := [1,75,172,81,294,46,279,220,268,322,51,21,16,136,43,17,346,6,339,161,146,113,62,23,134,58,324,98,69,69,172,227,213,130,292,96,147,313,266,137,317,128,84,58,36,200,357,98,226,193,193,201]
private noncomputable abbrev α := AdjoinRoot.root (dense f)
private noncomputable abbrev E (s : V) := AdjoinRoot.mk (dense f) (dense s)

private def c0 : V := [1]
private def c1 : V := [120,0,261,188,94,183,346,11,29,292,0,275,102,78,76,95,53,243,10,9,117,15,37,148,265,19,0,278,339,175,100,151,46,200,215,186,281,221,341,284,114,250,361,339,381,146,373,18,243,56,210]
private def c2 : V := [136,312,284,81,130,324,92,300,31,247,242,357,13,317,207,185,128,6,0,10,183,290,27,307,283,119,303,43,205,365,160,206,223,55,378,336,37,286,48,212,373,100,166,27,32,88,95,259,166,342,66]
private def c3 : V := [371,17,245,216,322,301,98,140,219,287,217,287,211,124,145,63,93,219,69,265,93,16,325,306,173,23,192,115,66,127,330,348,59,77,338,2,76,220,363,163,87,91,356,13,50,121,135,201,259,160,17]
private def c4 : V := [5,118,157,147,293,273,334,97,34,195,196,260,194,212,14,231,357,26,304,157,327,295,112,322,60,127,227,244,4,256,43,43,83,27,377,144,186,107,122,362,66,367,272,283,137,57,56,280,324,43,254]
private def c5 : V := [40,296,64,186,363,323,213,163,191,290,281,111,228,223,200,86,2,353,97,223,54,54,99,225,262,259,367,14,292,260,38,186,101,144,105,286,69,156,141,233,225,345,0,71,112,145,104,26,379,116,139]
private def c6 : V := [43,305,240,311,104,75,327,124,148,245,183,55,82,270,257,237,105,186,339,378,166,158,144,305,21,239,272,11,159,202,46,343,140,108,161,27,272,290,202,245,369,18,280,147,378,97,379,232,246,54,321]
private def c7 : V := [171,341,128,220,206,84,149,172,272,287,111,177,287,183,287,59,184,175,230,195,243,267,95,223,4,218,355,276,70,98,345,17,311,215,144,0,278,357,65,332,348,175,119,343,342,180,344,313,382,7]
private def c8 : V := [36,17,88,177,369,317,40,90,48,93,364,151,366,222,204,145,300,294,338,84,11,326,35,254,104,54,102,260,350,187,22,237,256,201,335,379,94,93,219,170,111,115,184,327,169,267,111,194,15,326,101]
private def c9 : V := [309,341,31,59,29,189,318,342,296,21,365,348,227,196,321,192,105,291,341,302,154,50,225,193,140,141,149,279,174,209,101,323,249,334,251,170,338,180,101,82,75,45,5,79,20,90,71,57,263,358,361]
private def c10 : V := [63,282,362,321,267,151,5,60,53,21,2,213,29,370,12,104,10,68,33,221,337,118,191,269,82,38,249,324,347,116,165,203,47,79,286,163,167,302,201,117,143,3,130,107,80,221,244,284,86,306,232]
private def c11 : V := [315,372,122,165,338,229,10,256,113,310,143,33,297,5,41,262,257,351,202,247,101,114,155,363,277,24,320,204,40,168,272,365,88,66,246,150,93,110,46,54,246,338,300,9,363,168,308,95,350,380,192]
private def c12 : V := [204,135,112,72,346,95,304,42,219,64,40,311,282,124,88,151,244,365,33,200,83,182,215,8,279,112,165,246,193,84,350,24,264,46,293,304,121,332,178,261,377,278,318,184,208,130,286,268,363,346,107]
private def c13 : V := [172,157,143,214,209,115,322,143,240,180,131,69,321,36,41,246,71,250,134,111,61,279,194,140,246,27,132,233,183,316,113,98,241,381,359,324,157,262,25,165,136,95,37,267,20,303,126,21,262,178,93]
private def c14 : V := [362,190,48,381,275,292,294,247,206,348,202,366,126,103,192,105,269,154,45,88,257,110,314,33,378,75,229,306,36,276,187,333,167,282,370,204,239,196,50,183,106,101,182,124,330,149,201,244,220,99,234]
private def c15 : V := [273,134,337,74,116,9,182,165,24,271,34,210,158,287,125,130,86,335,186,356,35,103,208,331,89,262,175,153,4,105,307,365,289,346,241,176,181,255,278,151,52,376,353,213,121,278,147,22,123,301,88]
private def c16 : V := [220,194,256,156,117,125,229,338,22,347,76,172,341,8,101,171,240,50,357,205,6,76,153,45,98,266,1,34,287,375,228,278,286,232,331,267,367,185,18,328,192,359,343,104,56,47,375,249,382,42,238]
private def c17 : V := [218,165,26,194,196,225,43,18,323,230,208,89,270,355,196,271,367,223,37,341,343,159,53,105,112,197,229,199,380,25,282,62,335,21,249,53,116,17,287,126,178,226,319,297,316,175,329,59,250,99,206]
private def c18 : V := [271,349,206,164,12,373,69,188,60,175,272,57,284,78,8,140,118,303,170,330,46,158,100,220,346,323,233,57,150,166,322,265,355,304,325,210,40,298,232,235,4,90,184,271,157,232,235,32,52,365,183]
private def c19 : V := [57,78,30,3,302,166,180,88,93,348,117,307,343,58,381,260,44,84,149,29,292,154,262,94,193,295,278,193,370,237,79,2,68,96,235,66,265,17,264,308,91,311,8,320,228,281,356,113,200,135,105]
private def c20 : V := [63,42,11,200,312,117,330,21,307,152,238,354,266,351,52,306,343,156,159,336,342,338,47,78,75,303,135,226,143,115,11,97,200,25,122,338,335,36,40,327,111,76,375,157,229,276,97,303,65,142,315]
private def c21 : V := [277,267,97,9,97,366,313,34,176,187,309,92,206,35,89,131,330,350,184,238,323,328,59,379,142,81,237,370,289,36,228,298,107,156,51,270,254,19,353,63,266,82,113,59,280,30,244,110,73,294,52]
private def c22 : V := [282,284,98,382,233,258,255,46,359,364,279,350,98,106,350,320,134,121,155,208,34,319,196,295,198,20,260,44,119,227,303,329,179,16,86,151,80,160,271,13,310,272,95,336,235,299,200,339,307,13,85]
private def c23 : V := [188,267,171,379,134,46,84,65,252,137,244,105,177,43,60,161,184,151,178,302,229,355,180,89,103,303,77,274,38,291,109,106,361,306,215,220,157,364,313,317,360,19,73,95,356,21,80,283,341,352,177]
private def c24 : V := [239,246,103,134,152,112,42,320,215,382,217,154,366,377,0,339,352,39,73,83,143,242,46,117,218,17,276,200,349,10,105,336,168,270,116,83,115,294,291,225,188,110,114,118,144,120,109,4,212,198,228]
private def c25 : V := [116,182,108,17,59,22,102,68,295,252,27,25,310,149,32,188,198,333,359,168,19,65,209,240,360,141,101,136,284,16,7,95,280,3,166,53,213,120,36,378,38,182,210,210,108,214,109,380,114,189,29]
private def c26 : V := [207,159,162,177,372,326,202,0,321,193,290,303,265,216,289,371,54,152,70,214,36,45,115,289,318,61,290,349,34,134,152,186,84,66,196,190,10,37,327,354,6,147,308,35,342,243,104,204,249,161,293]
private def c27 : V := [306,240,158,374,310,86,224,244,92,116,65,193,133,46,32,27,329,308,31,311,17,189,311,154,4,277,40,297,53,167,248,77,209,166,48,160,309,197,125,103,140,48,88,20,287,22,83,213,161,288,168]
private def c28 : V := [286,188,68,268,101,305,73,133,140,373,164,201,311,77,345,142,331,95,206,42,146,266,279,197,264,66,165,162,99,99,146,245,113,3,382,169,288,130,186,50,237,14,281,201,216,237,348,233,203,214,278]
private def c29 : V := [82,224,252,270,121,114,330,251,242,350,36,149,82,163,207,158,111,159,27,169,23,257,160,42,358,119,347,157,289,274,98,82,203,52,258,135,121,107,252,69,12,301,202,121,165,220,38,265,35,199,102]
private def c30 : V := [331,98,189,374,210,250,138,317,91,138,142,217,369,365,377,55,374,176,49,249,332,134,351,310,141,79,366,57,63,31,281,364,379,306,149,116,293,336,27,287,160,300,120,282,157,229,42,377,228,367,16]
private def c31 : V := [293,163,41,171,20,97,149,298,93,281,144,380,84,217,86,130,324,242,122,259,286,46,23,256,44,305,95,131,252,339,296,377,199,277,104,86,64,227,105,315,176,230,184,192,219,196,278,282,241,208,222]
private def c32 : V := [48,54,20,32,262,187,186,277,245,371,140,129,57,73,300,254,175,278,158,30,379,103,283,71,105,1,7,106,210,260,96,259,5,350,338,218,192,265,210,291,280,378,96,263,240,212,33,221,259,356,121]
private def c33 : V := [195,190,188,121,354,315,208,42,74,199,216,311,2,337,53,117,114,245,66,77,16,308,201,263,218,338,326,155,238,48,50,112,11,123,197,340,325,348,341,0,3,39,23,264,39,147,87,110,134,329,103]
private def c34 : V := [12,332,366,291,330,271,301,88,79,21,199,251,45,270,219,315,23,335,291,67,183,62,91,173,143,133,263,324,274,132,268,133,52,38,121,174,367,316,124,109,46,234,168,60,330,208,210,91,222,170,126]
private def c35 : V := [128,102,186,135,213,301,203,326,200,273,38,290,205,322,90,155,260,381,348,334,81,236,261,299,239,90,315,2,283,152,327,136,267,11,9,71,148,198,262,331,175,12,147,76,15,68,348,3,310,179,246]
private def c36 : V := [123,120,157,328,103,299,280,297,289,174,210,3,113,86,361,310,381,229,189,149,67,0,348,99,99,2,364,115,49,228,125,305,104,170,145,245,122,250,308,218,127,295,23,255,361,75,17,1,87,228,280]
private def c37 : V := [331,28,316,126,37,312,47,21,187,13,356,377,41,276,382,236,231,310,58,327,120,35,53,320,172,92,144,25,140,118,217,346,175,323,350,184,147,146,43,255,160,54,74,210,134,300,82,213,122,270,62]
private def c38 : V := [288,18,4,11,257,15,29,149,347,72,203,84,179,330,74,251,166,349,361,372,191,133,356,84,255,318,248,143,187,249,312,245,273,305,221,226,288,113,330,228,108,83,303,220,270,369,272,7,282,264,105]
private def c39 : V := [135,281,84,40,177,215,334,42,16,230,184,278,265,182,325,327,142,90,243,35,77,268,238,116,338,374,26,122,230,158,241,31,263,2,108,124,354,28,7,341,349,32,243,224,326,241,99,304,99,279,41]
private def c40 : V := [79,217,74,193,293,169,123,334,380,300,350,101,203,286,288,335,193,152,198,149,80,184,257,236,331,363,337,46,182,86,83,109,59,164,53,221,104,97,151,340,100,52,162,333,204,20,141,98,151,147,238]
private def c41 : V := [267,23,307,81,116,277,103,325,215,28,20,41,134,327,201,207,158,289,381,320,217,225,72,220,151,325,378,40,199,184,22,79,41,349,268,144,252,280,353,172,250,338,175,160,79,209,169,157,118,267,219]
private def c42 : V := [124,277,225,340,28,120,90,35,22,281,342,299,101,275,298,75,10,113,269,335,251,341,172,61,381,313,138,201,320,290,374,184,279,210,41,251,99,72,382,117,356,149,377,292,223,271,129,158,196,364,82]
private def c43 : V := [203,353,369,141,249,90,32,213,244,137,272,350,130,33,250,321,188,370,364,133,275,197,171,292,209,237,121,19,324,44,333,197,329,19,11,119,321,148,238,170,323,351,179,362,101,172,298,240,203,60,319]
private def c44 : V := [146,39,222,149,224,162,234,269,124,300,314,272,17,356,133,363,219,137,7,88,284,151,278,136,90,100,291,193,300,46,90,199,80,289,176,195,312,37,365,21,199,125,70,204,355,163,279,168,164,38,164]
private def c45 : V := [322,0,379,117,36,169,185,145,36,355,195,74,12,123,173,138,366,34,170,25,206,6,281,90,118,298,375,16,348,145,271,107,197,163,216,62,80,256,43,270,267,214,182,69,139,88,328,208,341,162,202]
private def c46 : V := [19,194,279,37,205,291,63,299,227,381,75,319,338,75,162,194,249,318,301,314,301,178,282,96,144,57,79,315,44,123,174,349,381,326,297,155,365,187,375,101,41,361,326,246,218,165,270,350,189,206,344]
private def c47 : V := [381,255,117,308,109,357,36,178,343,186,120,197,280,102,306,370,14,289,112,122,157,319,77,221,30,153,148,250,59,216,8,131,324,317,88,327,61,19,242,13,107,280,124,239,97,108,258,281,224,119,203]
private def c48 : V := [321,254,101,347,33,229,323,165,173,127,232,60,124,195,190,212,222,179,108,344,152,358,224,336,159,168,54,116,38,181,92,242,37,275,119,304,315,16,104,43,360,45,16,141,127,109,342,299,169,23,289]
private def c49 : V := [60,316,312,42,104,233,232,300,361,45,180,149,101,53,295,203,117,289,246,106,205,158,72,214,271,261,353,161,259,332,276,342,361,260,331,189,379,341,277,259,119,296,346,188,58,35,34,219,131,270,223]
private def c50 : V := [360,240,277,282,120,48,296,101,324,53,94,350,156,334,332,21,209,172,344,62,358,329,44,258,16,61,104,78,23,70,151,195,372,275,47,198,115,60,90,149,128,359,189,161,325,172,300,209,71,191,135]
private def cols : List V := [c0,c1,c2,c3,c4,c5,c6,c7,c8,c9,c10,c11,c12,c13,c14,c15,c16,c17,c18,c19,c20,c21,c22,c23,c24,c25,c26,c27,c28,c29,c30,c31,c32,c33,c34,c35,c36,c37,c38,c39,c40,c41,c42,c43,c44,c45,c46,c47,c48,c49,c50]

private def s0 : V := [0,1]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem bit0 : α^1 = E s0 :=
  AperyFinite.Packed.step f [1] s0 [] true 0 (firstState f) (by decide +kernel)

private def s1 : V := [0,0,1]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem bit1 : α^2 = E s1 :=
  AperyFinite.Packed.step f s0 s1 [] false 1 bit0 (by decide +kernel)

private def s2 : V := [0,0,0,0,0,1]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem bit2 : α^5 = E s2 :=
  AperyFinite.Packed.step f s1 s2 [] true 2 bit1 (by decide +kernel)

private def s3 : V := [0,0,0,0,0,0,0,0,0,0,0,1]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem bit3 : α^11 = E s3 :=
  AperyFinite.Packed.step f s2 s3 [] true 5 bit2 (by decide +kernel)

private def s4 : V := [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem bit4 : α^23 = E s4 :=
  AperyFinite.Packed.step f s3 s4 [] true 11 bit3 (by decide +kernel)

private def s5 : V := [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem bit5 : α^47 = E s5 :=
  AperyFinite.Packed.step f s4 s5 [] true 23 bit4 (by decide +kernel)

private def s6 : V := [59,277,308,206,290,178,317,134,302,177,162,166,199,297,216,352,221,160,231,281,371,162,140,182,87,5,114,177,342,14,168,251,17,73,42,108,152,307,21,295,215,137,212,304,251,169,23,58,51,280,289]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem bit6 : α^95 = E s6 :=
  AperyFinite.Packed.step f s5 s6 [324,318,161,231,284,44,138,148,207,306,173,6,30,289,263,129,209,140,82,162,378,359,272,168,68,237,58,274,219,204,257,19,205,293,133,58,341,31,40,106,346,370,145,244,242] true 47 bit5 (by decide +kernel)

private def s7 : V := [122,102,215,63,31,40,112,255,66,154,19,368,335,88,339,193,239,6,289,93,242,260,159,77,155,232,171,255,61,16,137,351,371,196,257,362,247,137,215,255,341,157,326,326,312,31,39,170,129,340,84]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem bit7 : α^191 = E s7 :=
  AperyFinite.Packed.step f s6 s7 [261,273,42,16,314,168,343,213,236,21,73,142,364,82,371,8,210,210,82,286,327,330,364,310,146,342,23,220,308,254,201,231,357,198,304,201,11,109,140,290,184,295,210,170,128,51,308,217,260,160,23] true 95 bit6 (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem bit8 : α^383 = E c1 :=
  AperyFinite.Packed.step f s7 c1 [263,138,64,198,315,330,221,164,185,31,283,126,19,216,25,374,319,305,249,360,166,298,142,357,281,151,306,254,52,266,48,309,348,207,337,377,372,287,166,253,284,157,38,235,164,8,159,70,356,266,138] true 191 bit7 (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem col0 : E c0 = α^(383*0) := by simp [c0,E,dense]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem col1 : E c1 = α^(383*1) := bit8.symm

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem col2 : E c2 = α^(383*2) :=
  AperyFinite.Packed.column f c1 c1 c2 [93,373,1,85,22,334,152,341,214,354,40,293,202,318,77,232,37,211,195,182,329,91,144,64,382,128,260,70,131,370,274,27,53,120,368,88,361,0,69,86,282,236,65,46,248,318,282,128,92,288] 1 col1 bit8.symm (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem col3 : E c3 = α^(383*3) :=
  AperyFinite.Packed.column f c2 c1 c3 [246,206,79,69,215,159,265,378,119,356,29,121,81,207,380,360,131,103,348,50,132,231,352,24,222,331,127,371,279,199,74,239,363,332,272,335,215,64,296,292,32,284,229,268,364,312,16,10,360,189] 2 col2 bit8.symm (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem col4 : E c4 = α^(383*4) :=
  AperyFinite.Packed.column f c3 c1 c4 [87,376,182,35,226,364,109,256,8,203,98,90,97,27,28,375,219,306,293,148,39,53,27,266,70,61,299,70,313,163,264,259,376,261,43,20,201,67,121,155,161,35,355,76,158,15,59,357,66,275] 3 col3 bit8.symm (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem col5 : E c5 = α^(383*5) :=
  AperyFinite.Packed.column f c4 c1 c5 [177,206,231,99,165,103,54,179,163,28,313,361,236,257,376,132,196,44,162,181,219,234,274,216,143,177,238,259,305,202,258,178,299,142,229,245,320,360,111,292,65,338,65,216,179,381,371,256,286,31] 4 col4 bit8.symm (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem col6 : E c6 = α^(383*6) :=
  AperyFinite.Packed.column f c5 c1 c6 [161,160,19,72,50,242,258,178,51,158,192,58,374,254,310,249,182,344,96,339,41,50,149,314,75,179,122,171,260,87,182,357,369,80,320,127,329,150,261,278,124,120,353,219,92,35,154,37,210,311] 5 col5 bit8.symm (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem col7 : E c7 = α^(383*7) :=
  AperyFinite.Packed.column f c6 c1 c7 [10,273,82,18,39,229,342,381,381,265,333,78,377,242,61,108,11,52,77,95,153,202,372,289,335,213,74,148,344,155,316,75,194,101,316,81,67,211,128,337,107,183,58,221,132,114,274,20,268,101] 6 col6 bit8.symm (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem col8 : E c8 = α^(383*8) :=
  AperyFinite.Packed.column f c7 c1 c8 [185,218,243,66,380,243,39,34,16,48,319,98,294,183,34,118,376,279,190,372,138,157,37,247,204,118,198,39,5,355,113,72,332,307,161,280,147,45,44,304,272,150,49,157,177,118,239,191,316] 7 col7 bit8.symm (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem col9 : E c9 = α^(383*9) :=
  AperyFinite.Packed.column f c8 c1 c9 [181,380,125,57,32,107,178,42,302,116,197,333,354,59,218,21,183,139,45,137,302,297,46,80,22,278,353,134,87,185,193,310,261,265,243,247,172,206,0,166,169,128,111,381,277,169,14,172,326,237] 8 col8 bit8.symm (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem col10 : E c10 = α^(383*10) :=
  AperyFinite.Packed.column f c9 c1 c10 [249,132,256,242,125,19,94,69,107,20,70,190,318,159,162,157,224,249,281,220,226,127,192,268,113,154,322,118,160,54,36,86,175,314,58,112,352,29,14,271,55,289,88,49,21,253,107,72,13,320] 9 col9 bit8.symm (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem col11 : E c11 = α^(383*11) :=
  AperyFinite.Packed.column f c10 c1 c11 [351,249,247,313,13,316,171,124,229,181,49,355,270,289,282,126,219,151,304,143,248,183,382,190,229,80,87,264,256,29,182,319,200,305,258,153,58,48,111,251,113,233,109,373,371,370,88,152,114,351] 10 col10 bit8.symm (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem col12 : E c12 = α^(383*12) :=
  AperyFinite.Packed.column f c11 c1 c12 [62,23,94,301,166,373,226,145,68,361,309,185,211,61,320,262,337,90,374,52,246,211,16,227,58,131,226,14,36,100,231,52,84,9,65,249,273,197,170,272,351,244,27,19,112,328,325,40,198,132] 11 col11 bit8.symm (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem col13 : E c13 = α^(383*13) :=
  AperyFinite.Packed.column f c12 c1 c13 [179,320,263,26,91,328,196,370,54,291,244,240,363,371,374,17,350,359,96,356,58,242,188,233,33,91,144,296,317,309,380,187,21,335,33,248,312,254,363,201,323,21,141,44,178,104,20,16,251,289] 12 col12 bit8.symm (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem col14 : E c14 = α^(383*14) :=
  AperyFinite.Packed.column f c13 c1 c14 [362,309,311,94,73,21,293,365,240,33,25,149,104,70,177,86,177,166,151,367,167,255,351,322,28,378,308,230,32,379,89,353,167,353,379,307,66,32,374,80,286,238,216,373,209,337,3,315,183,40] 13 col13 bit8.symm (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem col15 : E c15 = α^(383*15) :=
  AperyFinite.Packed.column f c14 c1 c15 [271,43,278,110,66,225,273,53,249,110,70,80,340,56,185,256,312,153,77,42,95,270,229,173,32,380,142,318,324,48,169,73,350,110,136,329,367,78,55,97,80,128,87,171,178,20,284,28,365,113] 14 col14 bit8.symm (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem col16 : E c16 = α^(383*16) :=
  AperyFinite.Packed.column f c15 c1 c16 [368,159,214,368,73,231,335,303,40,283,9,61,236,218,382,104,15,22,302,49,377,165,323,309,97,321,9,195,318,267,123,359,13,245,318,204,129,350,220,235,47,254,164,105,42,15,178,108,158,252] 15 col15 bit8.symm (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem col17 : E c17 = α^(383*17) :=
  AperyFinite.Packed.column f c16 c1 c17 [138,126,159,252,188,142,372,261,256,174,173,214,88,244,340,307,354,281,172,23,203,350,278,106,268,224,357,382,232,233,174,190,147,270,197,254,139,333,278,66,239,129,61,181,287,317,241,363,131,20] 16 col16 bit8.symm (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem col18 : E c18 = α^(383*18) :=
  AperyFinite.Packed.column f c17 c1 c18 [228,53,152,7,281,292,99,342,339,217,285,67,239,23,242,14,343,252,347,343,44,187,184,66,22,63,23,342,108,285,127,11,177,369,31,371,288,191,205,1,67,159,332,89,32,258,57,220,77,381] 17 col17 bit8.symm (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem col19 : E c19 = α^(383*19) :=
  AperyFinite.Packed.column f c18 c1 c19 [291,61,196,349,204,209,325,314,8,342,253,326,170,215,97,114,149,326,380,6,319,52,123,29,84,93,254,119,356,65,370,372,153,297,155,101,168,245,290,15,66,114,149,198,224,244,282,254,249,54] 18 col18 bit8.symm (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem col20 : E c20 = α^(383*20) :=
  AperyFinite.Packed.column f c19 c1 c20 [266,92,284,140,355,319,233,268,357,290,106,102,277,359,264,29,312,243,370,238,172,309,65,173,87,6,366,236,196,73,339,137,348,249,307,283,51,346,205,127,38,74,141,172,201,325,377,167,335,144] 19 col19 bit8.symm (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem col21 : E c21 = α^(383*21) :=
  AperyFinite.Packed.column f c20 c1 c21 [6,110,341,284,174,350,369,264,75,308,283,128,334,56,51,214,227,78,273,116,65,36,220,348,322,313,95,44,175,92,284,109,345,246,260,170,321,259,95,81,99,58,381,268,40,115,313,345,130,49] 20 col20 bit8.symm (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem col22 : E c22 = α^(383*22) :=
  AperyFinite.Packed.column f c21 c1 c22 [20,382,44,132,69,344,20,350,373,228,253,58,165,263,180,134,129,184,141,27,145,134,108,280,235,42,287,7,172,45,175,208,218,204,95,343,60,354,373,273,347,225,140,39,345,198,146,263,183,323] 21 col21 bit8.symm (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem col23 : E c23 = α^(383*23) :=
  AperyFinite.Packed.column f c22 c1 c23 [331,179,280,167,255,105,200,30,339,331,211,290,254,123,63,130,196,86,240,27,170,266,338,89,85,226,309,303,89,156,310,252,310,324,0,193,280,49,141,120,130,50,157,381,253,153,341,28,148,226] 22 col22 bit8.symm (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem col24 : E c24 = α^(383*24) :=
  AperyFinite.Packed.column f c23 c1 c24 [107,23,332,252,335,76,292,111,108,368,216,94,367,172,37,359,1,367,182,290,82,162,32,294,311,327,238,19,367,302,159,103,77,353,58,257,141,325,176,310,131,145,202,171,102,222,342,130,257,2] 23 col23 bit8.symm (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem col25 : E c25 = α^(383*25) :=
  AperyFinite.Packed.column f c24 c1 c25 [222,49,217,171,137,264,160,312,262,66,48,194,96,242,218,79,319,177,244,360,77,46,15,2,375,204,90,258,131,153,248,55,286,217,205,76,194,217,266,364,311,220,372,231,302,277,291,14,67,61] 24 col24 bit8.symm (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem col26 : E c26 = α^(383*26) :=
  AperyFinite.Packed.column f c25 c1 c26 [308,113,7,220,141,42,329,277,7,118,367,249,239,281,135,128,273,245,33,149,319,349,201,78,68,139,305,298,66,317,364,256,354,152,257,236,14,63,75,99,321,79,171,124,254,354,344,212,76,379] 25 col25 bit8.symm (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem col27 : E c27 = α^(383*27) :=
  AperyFinite.Packed.column f c26 c1 c27 [22,338,130,207,270,214,182,129,327,328,381,185,248,343,141,51,82,81,231,350,122,318,374,16,65,176,141,37,79,24,168,119,137,380,228,140,5,267,107,333,117,48,55,82,17,268,332,39,269,369] 26 col26 bit8.symm (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem col28 : E c28 = α^(383*28) :=
  AperyFinite.Packed.column f c27 c1 c28 [49,42,239,80,364,309,238,211,312,174,153,54,225,72,294,190,83,14,136,103,254,196,162,17,187,185,238,271,28,189,131,165,105,211,208,16,121,131,345,331,96,315,204,10,87,21,257,352,11,307] 27 col27 bit8.symm (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem col29 : E c29 = α^(383*29) :=
  AperyFinite.Packed.column f c28 c1 c29 [151,287,204,381,120,337,289,258,169,77,299,109,230,112,153,273,271,331,371,284,264,232,194,358,36,196,64,145,259,298,207,261,143,362,153,52,345,280,302,324,357,135,280,77,338,325,155,222,264,239] 28 col28 bit8.symm (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem col30 : E c30 = α^(383*30) :=
  AperyFinite.Packed.column f c29 c1 c30 [317,326,55,116,181,163,363,193,50,360,63,140,146,57,70,382,105,221,50,381,29,107,203,292,254,329,191,219,9,45,242,6,281,140,268,86,380,188,341,323,287,124,2,153,261,18,41,154,184,118] 29 col29 bit8.symm (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem col31 : E c31 = α^(383*31) :=
  AperyFinite.Packed.column f c30 c1 c31 [361,225,189,226,20,179,331,93,56,136,241,180,70,263,193,227,88,38,374,293,106,131,316,22,360,365,339,120,188,19,236,132,25,25,281,255,98,185,338,235,244,174,79,273,64,181,47,373,263,11] 30 col30 bit8.symm (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem col32 : E c32 = α^(383*32) :=
  AperyFinite.Packed.column f c31 c1 c32 [259,81,110,269,162,186,192,353,356,147,211,32,336,26,163,39,216,357,20,374,343,150,11,170,307,81,223,246,135,234,217,212,212,293,30,204,54,305,309,332,233,66,130,239,97,39,374,153,19,9] 31 col31 bit8.symm (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem col33 : E c33 = α^(383*33) :=
  AperyFinite.Packed.column f c32 c1 c33 [203,257,381,44,70,335,194,267,180,339,273,159,132,56,260,129,88,356,160,333,299,277,145,217,120,4,350,106,7,169,266,319,27,111,271,54,382,359,365,66,322,85,358,371,132,357,304,54,354,155] 32 col32 bit8.symm (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem col34 : E c34 = α^(383*34) :=
  AperyFinite.Packed.column f c33 c1 c34 [25,294,13,185,328,301,89,21,200,151,11,3,304,213,133,338,150,98,23,162,378,47,237,377,363,320,229,44,94,246,195,143,331,54,373,251,378,164,39,136,103,326,22,133,15,31,2,163,99,382] 33 col33 bit8.symm (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem col35 : E c35 = α^(383*35) :=
  AperyFinite.Packed.column f c34 c1 c35 [163,320,192,69,241,114,38,223,242,355,172,237,13,285,290,366,209,181,274,274,240,37,255,24,322,147,77,51,275,298,296,150,292,79,177,130,338,271,344,345,56,360,195,215,12,157,57,258,216,326] 34 col34 bit8.symm (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem col36 : E c36 = α^(383*36) :=
  AperyFinite.Packed.column f c35 c1 c36 [300,344,2,175,190,270,273,185,251,205,381,106,112,240,330,267,266,297,361,77,230,41,48,100,155,56,24,264,65,338,100,320,13,87,347,259,119,231,180,219,342,96,198,118,182,116,236,128,51,217] 35 col35 bit8.symm (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem col37 : E c37 = α^(383*37) :=
  AperyFinite.Packed.column f c36 c1 c37 [258,1,48,68,48,318,256,303,226,209,4,297,312,195,118,325,369,160,90,198,18,168,210,382,175,169,181,284,189,333,133,135,235,22,134,148,165,59,164,194,33,156,289,161,346,86,154,168,260,1] 36 col36 bit8.symm (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem col38 : E c38 = α^(383*38) :=
  AperyFinite.Packed.column f c37 c1 c38 [366,21,32,346,279,327,178,381,223,50,186,375,12,242,154,75,348,228,118,99,254,205,28,75,61,332,328,89,83,191,252,233,187,286,58,33,68,58,166,73,10,193,287,67,325,32,367,228,242,282] 37 col37 bit8.symm (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem col39 : E c39 = α^(383*39) :=
  AperyFinite.Packed.column f c38 c1 c39 [338,275,250,15,184,112,237,173,169,34,81,295,328,165,319,110,206,62,168,315,137,312,204,173,367,307,297,209,348,117,31,351,119,340,319,278,102,320,189,35,291,145,194,177,51,22,305,326,304,144] 38 col38 bit8.symm (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem col40 : E c40 = α^(383*40) :=
  AperyFinite.Packed.column f c39 c1 c40 [35,238,306,222,347,238,21,132,55,239,119,235,194,221,276,130,3,259,106,347,115,187,376,3,160,115,264,199,317,303,3,129,152,21,316,158,157,4,267,330,134,109,124,361,35,326,342,52,104,100] 39 col39 bit8.symm (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem col41 : E c41 = α^(383*41) :=
  AperyFinite.Packed.column f c40 c1 c41 [21,313,190,269,197,278,134,264,144,229,83,125,364,300,285,202,367,208,17,226,29,368,126,15,126,211,208,72,242,49,137,62,362,367,184,246,345,138,82,302,46,169,101,284,45,118,3,207,275,20] 40 col40 bit8.symm (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem col42 : E c42 = α^(383*42) :=
  AperyFinite.Packed.column f c41 c1 c42 [127,235,191,164,85,97,70,92,366,355,372,134,93,262,179,159,162,339,95,60,90,290,183,319,208,70,240,11,32,196,379,329,80,273,293,154,35,123,197,12,341,187,167,97,88,130,264,179,80,366] 41 col41 bit8.symm (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem col43 : E c43 = α^(383*43) :=
  AperyFinite.Packed.column f c42 c1 c43 [123,299,94,36,359,37,358,250,260,154,211,332,349,120,210,153,379,61,12,101,252,85,170,173,51,258,152,152,183,83,69,338,88,364,167,248,47,155,75,103,79,133,122,74,131,264,177,371,314,200] 42 col42 bit8.symm (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem col44 : E c44 = α^(383*44) :=
  AperyFinite.Packed.column f c43 c1 c44 [85,327,63,316,157,161,196,69,76,43,5,93,185,336,109,181,323,267,80,357,24,308,258,217,42,124,226,19,108,308,279,179,327,72,380,346,180,29,348,74,182,127,246,64,189,174,285,379,190,339] 43 col43 bit8.symm (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem col45 : E c45 = α^(383*45) :=
  AperyFinite.Packed.column f c44 c1 c45 [346,178,314,8,202,156,84,317,281,182,60,16,285,1,4,265,173,326,274,34,320,59,91,295,148,204,121,182,110,213,333,236,356,166,43,212,359,343,233,350,302,48,152,13,321,337,376,259,10,17] 44 col44 bit8.symm (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem col46 : E c46 = α^(383*46) :=
  AperyFinite.Packed.column f c45 c1 c46 [321,243,271,205,154,74,238,314,288,250,173,137,310,293,169,169,23,160,24,134,3,31,301,192,120,135,122,181,50,380,132,17,146,313,169,134,332,296,309,83,30,283,217,269,132,52,258,42,363,91] 45 col45 bit8.symm (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem col47 : E c47 = α^(383*47) :=
  AperyFinite.Packed.column f c46 c1 c47 [367,96,170,115,30,328,171,297,39,323,290,318,354,58,250,299,24,213,331,95,145,324,380,182,324,35,379,119,292,126,341,150,57,179,348,285,179,103,130,240,119,134,375,289,161,18,306,51,144,45] 46 col46 bit8.symm (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem col48 : E c48 = α^(383*48) :=
  AperyFinite.Packed.column f c47 c1 c48 [205,34,119,176,6,40,52,229,195,326,355,213,212,311,2,145,308,88,45,93,69,309,372,322,227,13,259,225,343,112,32,232,132,266,279,94,1,235,203,154,312,130,150,322,334,351,155,339,183,355] 47 col47 bit8.symm (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem col49 : E c49 = α^(383*49) :=
  AperyFinite.Packed.column f c48 c1 c49 [160,163,309,276,96,178,340,318,151,154,94,247,173,140,381,193,226,205,213,305,177,164,369,181,326,74,100,93,21,2,34,91,85,327,191,250,336,249,249,114,288,85,170,223,76,31,116,251,345,79] 48 col48 bit8.symm (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem col50 : E c50 = α^(383*50) :=
  AperyFinite.Packed.column f c49 c1 c50 [329,366,191,333,302,126,80,331,3,226,306,137,266,355,38,148,15,191,11,145,162,6,236,165,36,236,365,290,137,269,11,345,103,274,0,133,210,381,289,55,382,95,78,378,340,297,313,314,366,273] 49 col49 bit8.symm (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem columns : columnsOK f 0 cols :=
  ⟨col0, col1, col2, col3, col4, col5, col6, col7, col8, col9, col10, col11, col12, col13, col14, col15, col16, col17, col18, col19, col20, col21, col22, col23, col24, col25, col26, col27, col28, col29, col30, col31, col32, col33, col34, col35, col36, col37, col38, col39, col40, col41, col42, col43, col44, col45, col46, col47, col48, col49, col50, trivial⟩

private def q0 : V := [0,1]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem frob0 : α^(383^0) = E q0 := by simp [q0,E,dense,α]

private def q1 : V := c1
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem frob1 : α^(383^1) = E q1 :=
  AperyFinite.Packed.row f q0 q1 cols 0 columns (by decide) frob0 (by decide +kernel)

private def q2 : V := [133,130,65,47,193,99,382,243,260,145,149,185,234,12,322,72,139,297,133,114,134,130,349,40,126,325,345,156,133,127,366,11,352,78,265,304,371,6,211,63,330,314,9,302,272,337,206,344,269,209,188]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem frob2 : α^(383^2) = E q2 :=
  AperyFinite.Packed.row f q1 q2 cols 1 columns (by decide) frob1 (by decide +kernel)

private def q3 : V := [361,56,358,341,142,49,102,111,250,314,302,73,343,106,364,160,250,367,130,368,39,319,0,320,177,311,182,143,207,308,320,47,111,71,225,321,147,110,169,97,29,329,127,280,111,359,256,63,263,348,56]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem frob3 : α^(383^3) = E q3 :=
  AperyFinite.Packed.row f q2 q3 cols 2 columns (by decide) frob2 (by decide +kernel)

private def q4 : V := [177,265,49,37,291,22,165,262,146,367,293,146,326,101,340,201,340,184,219,15,135,152,311,382,49,158,376,289,10,52,12,233,320,34,84,55,90,163,224,334,126,184,270,154,163,139,221,170,62,55,307]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem frob4 : α^(383^4) = E q4 :=
  AperyFinite.Packed.row f q3 q4 cols 3 columns (by decide) frob3 (by decide +kernel)

private def q5 : V := [211,164,34,177,122,158,295,230,22,332,30,312,286,79,289,290,161,0,192,361,307,357,218,266,167,133,74,228,133,80,138,105,173,10,274,330,32,241,373,243,182,192,344,130,180,21,251,172,328,335,208]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem frob5 : α^(383^5) = E q5 :=
  AperyFinite.Packed.row f q4 q5 cols 4 columns (by decide) frob4 (by decide +kernel)

private def q6 : V := [284,64,282,300,111,312,181,45,246,221,202,359,328,78,169,49,84,32,311,71,240,268,381,124,70,104,288,21,305,103,140,258,56,300,162,298,240,232,185,343,273,233,98,176,102,353,12,356,226,101,341]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem frob6 : α^(383^6) = E q6 :=
  AperyFinite.Packed.row f q5 q6 cols 5 columns (by decide) frob5 (by decide +kernel)

private def q7 : V := [300,143,201,353,362,325,7,217,77,288,211,352,209,103,123,92,372,122,343,145,146,113,205,10,224,59,195,186,118,252,333,135,15,149,363,182,119,187,17,242,111,329,19,280,215,370,139,297,40,53,139]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem frob7 : α^(383^7) = E q7 :=
  AperyFinite.Packed.row f q6 q7 cols 6 columns (by decide) frob6 (by decide +kernel)

private def q8 : V := [283,236,53,214,353,192,227,326,88,139,236,13,157,184,63,360,240,227,101,201,307,162,361,224,150,197,66,323,95,329,122,1,291,92,187,350,369,374,255,152,277,354,364,183,57,328,34,267,348,84,244]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem frob8 : α^(383^8) = E q8 :=
  AperyFinite.Packed.row f q7 q8 cols 7 columns (by decide) frob7 (by decide +kernel)

private def q9 : V := [69,168,255,63,53,67,171,276,74,226,24,265,62,350,80,328,337,199,340,147,7,167,269,25,209,62,285,299,152,172,95,195,3,35,174,304,190,38,1,275,79,221,150,299,134,252,214,120,132,48,82]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem frob9 : α^(383^9) = E q9 :=
  AperyFinite.Packed.row f q8 q9 cols 8 columns (by decide) frob8 (by decide +kernel)

private def q10 : V := [365,109,141,6,276,5,63,11,72,309,130,79,236,56,174,116,357,5,108,101,169,12,243,145,269,224,9,288,241,86,189,4,364,334,211,72,49,128,55,347,203,249,104,43,38,116,30,294,276,334,81]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem frob10 : α^(383^10) = E q10 :=
  AperyFinite.Packed.row f q9 q10 cols 9 columns (by decide) frob9 (by decide +kernel)

private def q11 : V := [353,377,131,186,166,9,175,286,117,6,247,314,67,284,84,88,73,200,283,112,132,296,332,20,41,55,122,27,64,149,299,290,208,65,351,212,361,45,258,282,61,43,330,84,371,267,237,359,97,17,65]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem frob11 : α^(383^11) = E q11 :=
  AperyFinite.Packed.row f q10 q11 cols 10 columns (by decide) frob10 (by decide +kernel)

private def q12 : V := [263,45,143,353,19,232,0,167,2,242,35,31,147,331,141,159,108,170,139,18,196,146,326,115,68,55,328,115,191,208,272,137,53,261,164,40,106,283,98,137,302,86,196,19,157,60,241,245,152,163,84]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem frob12 : α^(383^12) = E q12 :=
  AperyFinite.Packed.row f q11 q12 cols 11 columns (by decide) frob11 (by decide +kernel)

private def q13 : V := [177,281,39,198,95,358,312,269,296,174,179,171,307,178,277,38,25,1,84,247,256,226,352,363,203,262,281,73,258,134,35,5,301,314,370,316,195,192,66,219,125,190,286,129,152,295,10,302,0,34,364]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem frob13 : α^(383^13) = E q13 :=
  AperyFinite.Packed.row f q12 q13 cols 12 columns (by decide) frob12 (by decide +kernel)

private def q14 : V := [369,22,330,239,198,286,117,190,381,381,339,0,291,107,326,319,248,60,238,45,190,297,321,168,28,194,93,323,16,337,231,93,278,115,88,234,377,226,271,199,117,112,203,274,124,344,204,333,301,264,162]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem frob14 : α^(383^14) = E q14 :=
  AperyFinite.Packed.row f q13 q14 cols 13 columns (by decide) frob13 (by decide +kernel)

private def q15 : V := [35,334,107,314,207,110,306,303,55,10,229,345,263,295,111,13,6,231,84,26,103,110,22,41,167,351,99,155,164,318,96,201,2,245,223,87,76,358,230,243,145,184,17,326,315,167,114,20,357,203,312]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem frob15 : α^(383^15) = E q15 :=
  AperyFinite.Packed.row f q14 q15 cols 14 columns (by decide) frob14 (by decide +kernel)

private def q16 : V := [214,4,202,196,236,207,28,308,145,111,188,208,74,278,25,293,199,314,184,17,114,171,278,192,120,206,151,280,190,268,236,330,238,359,229,210,115,110,121,330,326,103,320,88,271,121,109,149,119,8,264]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem frob16 : α^(383^16) = E q16 :=
  AperyFinite.Packed.row f q15 q16 cols 15 columns (by decide) frob15 (by decide +kernel)

private def q17 : V := [159,127,338,44,157,109,382,362,350,202,171,53,17,356,191,35,106,196,70,299,206,8,177,346,113,2,165,26,231,302,311,134,176,341,227,118,111,77,28,257,288,228,92,373,64,24,218,20,225,325,296]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem frob17 : α^(383^17) = E q17 :=
  AperyFinite.Packed.row f q16 q17 cols 16 columns (by decide) frob16 (by decide +kernel)

private def q18 : V := [192,85,124,118,301,218,125,342,47,311,316,164,359,266,221,343,140,64,96,32,0,204,164,292,367,38,29,41,196,317,167,265,169,153,279,113,284,255,48,320,14,215,165,153,116,190,330,310,172,132,290]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem frob18 : α^(383^18) = E q18 :=
  AperyFinite.Packed.row f q17 q18 cols 17 columns (by decide) frob17 (by decide +kernel)

private def q19 : V := [0,286,212,206,33,245,234,342,212,5,374,325,309,2,0,298,174,50,79,276,293,320,146,5,31,290,48,286,218,93,202,81,362,323,137,178,32,200,12,238,114,157,252,133,146,118,65,276,256,168,210]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem frob19 : α^(383^19) = E q19 :=
  AperyFinite.Packed.row f q18 q19 cols 18 columns (by decide) frob18 (by decide +kernel)

private def q20 : V := [196,382,325,149,61,219,278,371,24,207,105,251,96,262,249,139,161,324,62,259,231,169,307,62,10,367,58,107,243,186,163,264,196,115,6,144,136,58,117,30,60,292,93,208,303,238,130,160,107,97,103]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem frob20 : α^(383^20) = E q20 :=
  AperyFinite.Packed.row f q19 q20 cols 19 columns (by decide) frob19 (by decide +kernel)

private def q21 : V := [374,113,62,42,305,68,381,165,279,329,40,48,295,213,102,21,43,5,300,189,268,54,257,60,84,327,288,305,349,194,79,304,211,347,262,140,103,148,1,111,187,36,172,138,98,0,128,289,16,166,5]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem frob21 : α^(383^21) = E q21 :=
  AperyFinite.Packed.row f q20 q21 cols 20 columns (by decide) frob20 (by decide +kernel)

private def q22 : V := [310,361,201,273,238,177,29,139,305,362,107,189,108,148,205,281,184,234,144,308,334,104,351,31,234,262,275,115,293,362,234,105,279,167,370,299,228,278,25,176,65,287,132,116,223,157,115,246,40,337,53]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem frob22 : α^(383^22) = E q22 :=
  AperyFinite.Packed.row f q21 q22 cols 21 columns (by decide) frob21 (by decide +kernel)

private def q23 : V := [270,169,134,255,249,185,44,254,132,268,265,335,182,103,339,254,25,58,253,311,371,380,105,340,274,351,295,210,310,247,19,178,250,47,128,166,92,239,145,1,124,92,323,219,333,15,80,109,162,50,379]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem frob23 : α^(383^23) = E q23 :=
  AperyFinite.Packed.row f q22 q23 cols 22 columns (by decide) frob22 (by decide +kernel)

private def q24 : V := [62,312,308,124,302,11,177,262,145,88,37,9,96,20,215,140,50,185,28,136,131,209,147,262,88,83,156,140,326,170,33,8,365,201,119,225,92,279,120,371,90,105,373,230,117,235,74,170,35,202,61]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem frob24 : α^(383^24) = E q24 :=
  AperyFinite.Packed.row f q23 q24 cols 23 columns (by decide) frob23 (by decide +kernel)

private def q25 : V := [100,139,250,168,230,241,97,60,344,202,103,334,54,290,34,344,2,224,228,358,264,376,53,169,298,201,322,300,143,118,7,145,281,319,318,314,92,204,181,108,343,229,340,355,127,60,236,263,283,319,221]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem frob25 : α^(383^25) = E q25 :=
  AperyFinite.Packed.row f q24 q25 cols 24 columns (by decide) frob24 (by decide +kernel)

private def q26 : V := [342,309,128,117,341,347,301,303,124,226,173,247,6,16,300,127,123,274,359,205,237,201,140,172,119,143,317,114,63,83,9,231,107,110,38,118,147,56,55,200,19,205,105,215,169,98,81,265,129,110,274]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem frob26 : α^(383^26) = E q26 :=
  AperyFinite.Packed.row f q25 q26 cols 25 columns (by decide) frob25 (by decide +kernel)

private def q27 : V := [88,7,126,207,304,235,178,307,158,269,349,285,80,241,353,70,180,357,267,198,147,242,159,133,29,179,333,65,183,190,114,346,262,93,95,338,328,265,318,26,334,45,220,199,218,331,264,57,303,172,192]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem frob27 : α^(383^27) = E q27 :=
  AperyFinite.Packed.row f q26 q27 cols 26 columns (by decide) frob26 (by decide +kernel)

private def q28 : V := [345,103,7,182,195,221,120,142,153,367,172,241,68,38,247,6,82,226,240,66,314,145,77,48,298,259,159,274,17,27,16,129,235,305,89,12,221,189,321,335,253,360,79,129,51,90,184,284,261,257,237]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem frob28 : α^(383^28) = E q28 :=
  AperyFinite.Packed.row f q27 q28 cols 27 columns (by decide) frob27 (by decide +kernel)

private def q29 : V := [301,134,162,52,375,83,196,269,241,2,258,43,48,218,200,275,236,176,131,316,11,78,157,270,0,287,187,103,239,279,281,324,83,27,259,342,370,81,41,269,172,285,207,138,96,334,204,327,17,8,327]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem frob29 : α^(383^29) = E q29 :=
  AperyFinite.Packed.row f q28 q29 cols 28 columns (by decide) frob28 (by decide +kernel)

private def q30 : V := [373,196,244,282,304,304,379,221,285,0,241,67,128,179,290,240,101,351,218,214,274,157,240,265,269,224,42,376,334,0,72,207,346,255,364,375,116,352,21,179,92,282,137,71,165,267,273,31,192,47,205]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem frob30 : α^(383^30) = E q30 :=
  AperyFinite.Packed.row f q29 q30 cols 29 columns (by decide) frob29 (by decide +kernel)

private def q31 : V := [24,177,329,106,208,347,88,354,78,203,254,177,346,303,269,220,238,135,85,50,133,207,270,94,120,88,253,346,303,212,367,123,169,216,347,186,164,350,365,236,35,243,175,354,269,183,358,109,164,115,364]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem frob31 : α^(383^31) = E q31 :=
  AperyFinite.Packed.row f q30 q31 cols 30 columns (by decide) frob30 (by decide +kernel)

private def q32 : V := [74,203,41,182,297,321,12,315,165,254,48,6,169,94,334,173,33,7,179,97,3,21,47,201,158,152,62,355,33,260,136,229,260,290,347,181,225,315,259,380,318,228,317,329,22,346,265,176,148,42,330]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem frob32 : α^(383^32) = E q32 :=
  AperyFinite.Packed.row f q31 q32 cols 31 columns (by decide) frob31 (by decide +kernel)

private def q33 : V := [370,238,271,376,254,116,292,309,297,232,243,212,87,58,257,145,245,28,303,368,95,56,281,344,213,249,4,213,69,176,124,2,224,147,3,175,222,368,367,133,63,82,125,37,67,124,198,205,48,80,163]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem frob33 : α^(383^33) = E q33 :=
  AperyFinite.Packed.row f q32 q33 cols 32 columns (by decide) frob32 (by decide +kernel)

private def q34 : V := [364,170,126,233,93,242,161,125,235,169,257,140,324,115,29,161,216,246,104,80,98,75,107,181,292,314,57,215,98,17,185,296,212,56,210,365,93,341,222,123,70,47,379,215,316,249,140,61,196,180,268]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem frob34 : α^(383^34) = E q34 :=
  AperyFinite.Packed.row f q33 q34 cols 33 columns (by decide) frob33 (by decide +kernel)

private def q35 : V := [26,150,3,265,1,287,216,273,322,78,347,50,259,222,187,168,227,212,82,72,321,373,216,341,124,178,225,148,288,319,76,246,29,12,144,74,66,208,382,170,270,303,98,23,311,114,382,223,12,207,18]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem frob35 : α^(383^35) = E q35 :=
  AperyFinite.Packed.row f q34 q35 cols 34 columns (by decide) frob34 (by decide +kernel)

private def q36 : V := [76,134,246,376,53,288,215,124,336,129,278,78,353,228,43,250,239,162,58,31,295,343,74,308,69,315,246,343,319,302,121,15,116,171,265,68,304,136,172,59,238,74,137,221,266,159,102,323,237,86,118]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem frob36 : α^(383^36) = E q36 :=
  AperyFinite.Packed.row f q35 q36 cols 35 columns (by decide) frob35 (by decide +kernel)

private def q37 : V := [65,273,345,316,178,45,109,382,266,42,112,31,269,334,52,77,126,196,226,232,109,119,112,339,68,24,77,162,328,348,147,242,260,221,116,216,372,320,179,93,337,115,359,35,236,7,370,187,186,258,317]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem frob37 : α^(383^37) = E q37 :=
  AperyFinite.Packed.row f q36 q37 cols 36 columns (by decide) frob36 (by decide +kernel)

private def q38 : V := [49,305,134,147,181,231,111,222,377,20,323,338,214,367,253,157,214,36,122,57,302,49,137,220,263,182,167,108,61,184,163,98,85,5,242,244,21,49,22,0,270,284,47,120,119,84,269,9,111,116,281]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem frob38 : α^(383^38) = E q38 :=
  AperyFinite.Packed.row f q37 q38 cols 37 columns (by decide) frob37 (by decide +kernel)

private def q39 : V := [38,41,71,83,77,98,76,74,118,372,127,279,81,203,163,365,293,86,71,255,53,301,99,363,253,382,257,54,168,362,218,95,131,112,296,154,241,134,265,193,180,176,316,245,156,173,333,86,283,233,161]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem frob39 : α^(383^39) = E q39 :=
  AperyFinite.Packed.row f q38 q39 cols 38 columns (by decide) frob38 (by decide +kernel)

private def q40 : V := [283,130,179,342,302,256,210,61,157,192,381,102,103,173,123,284,145,14,300,26,37,216,55,314,310,96,88,74,179,13,274,179,190,357,38,146,5,99,336,272,100,362,169,342,127,44,284,138,9,156,81]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem frob40 : α^(383^40) = E q40 :=
  AperyFinite.Packed.row f q39 q40 cols 39 columns (by decide) frob39 (by decide +kernel)

private def q41 : V := [43,79,323,108,194,80,348,2,185,249,104,358,380,58,313,29,185,100,24,144,267,32,12,141,172,64,196,317,371,175,196,349,127,37,224,331,287,153,185,33,81,63,66,120,98,135,202,131,129,370,276]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem frob41 : α^(383^41) = E q41 :=
  AperyFinite.Packed.row f q40 q41 cols 40 columns (by decide) frob40 (by decide +kernel)

private def q42 : V := [58,178,332,138,230,108,324,297,57,314,99,242,310,171,111,202,310,44,320,360,314,61,4,329,74,259,24,195,267,342,27,290,38,71,327,23,171,327,368,374,73,124,155,208,27,350,249,157,137,363]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem frob42 : α^(383^42) = E q42 :=
  AperyFinite.Packed.row f q41 q42 cols 41 columns (by decide) frob41 (by decide +kernel)

private def q43 : V := [258,211,112,278,57,339,330,171,298,263,234,80,323,242,177,381,331,57,200,46,19,226,210,227,357,202,95,379,17,232,146,208,372,17,371,93,190,113,179,87,189,320,262,219,175,42,284,165,108,197,244]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem frob43 : α^(383^43) = E q43 :=
  AperyFinite.Packed.row f q42 q43 cols 42 columns (by decide) frob42 (by decide +kernel)

private def q44 : V := [251,301,30,168,302,42,202,353,226,171,30,202,242,180,73,246,177,181,378,161,366,107,220,82,123,325,220,78,69,57,201,131,182,275,46,241,17,167,326,14,369,70,355,23,165,170,177,191,28,133,317]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem frob44 : α^(383^44) = E q44 :=
  AperyFinite.Packed.row f q43 q44 cols 43 columns (by decide) frob43 (by decide +kernel)

private def q45 : V := [345,181,67,225,306,372,4,278,70,181,205,367,178,284,159,30,379,37,300,372,142,13,75,305,21,324,232,275,187,308,270,273,179,367,259,159,356,214,172,190,381,221,221,146,239,178,39,41,90,169,180]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem frob45 : α^(383^45) = E q45 :=
  AperyFinite.Packed.row f q44 q45 cols 44 columns (by decide) frob44 (by decide +kernel)

private def q46 : V := [168,39,145,361,330,173,117,241,347,11,353,254,267,17,113,254,319,344,238,2,195,22,66,13,31,12,97,343,169,72,308,46,209,149,167,357,96,312,188,236,231,255,170,15,20,252,120,32,258,72,34]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem frob46 : α^(383^46) = E q46 :=
  AperyFinite.Packed.row f q45 q46 cols 45 columns (by decide) frob45 (by decide +kernel)

private def q47 : V := [7,50,290,126,328,356,119,287,348,258,27,155,21,57,163,299,163,74,343,50,298,335,67,6,332,285,258,158,195,137,261,274,119,179,224,346,331,51,220,257,125,101,351,347,150,338,22,353,229,302,23]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem frob47 : α^(383^47) = E q47 :=
  AperyFinite.Packed.row f q46 q47 cols 46 columns (by decide) frob46 (by decide +kernel)

private def q48 : V := [188,41,306,270,25,281,11,128,135,35,115,196,325,277,54,210,81,69,382,5,137,208,177,199,128,201,9,352,368,77,85,70,188,25,371,288,170,15,90,360,194,107,199,323,81,256,153,217,158,218,158]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem frob48 : α^(383^48) = E q48 :=
  AperyFinite.Packed.row f q47 q48 cols 47 columns (by decide) frob47 (by decide +kernel)

private def q49 : V := [382,115,287,202,10,191,27,325,44,111,138,226,298,39,316,73,242,106,311,212,302,105,276,63,282,262,67,206,156,348,220,80,156,58,23,157,297,190,367,308,153,266,232,52,220,226,207,365,276,109,61]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem frob49 : α^(383^49) = E q49 :=
  AperyFinite.Packed.row f q48 q49 cols 48 columns (by decide) frob48 (by decide +kernel)

private def q50 : V := [83,288,283,225,219,125,39,375,72,279,12,363,131,32,93,222,47,150,175,259,33,352,202,84,106,316,224,374,169,351,210,263,196,196,45,154,94,118,220,29,177,326,320,35,93,313,5,90,208,318,221]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem frob50 : α^(383^50) = E q50 :=
  AperyFinite.Packed.row f q49 q50 cols 49 columns (by decide) frob49 (by decide +kernel)

private def q51 : V := [0,1]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem frob51 : α^(383^51) = E q51 :=
  AperyFinite.Packed.row f q50 q51 cols 50 columns (by decide) frob50 (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem divides : dense f ∣ frobeniusDifference 383 51 :=
  terminal 383 51 f q51 frob51 (by simp [q51,dense])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem coprime1 : IsCoprime (dense f) (frobeniusDifference 383 1) :=
  AperyFinite.Packed.coprime 1 f q1 [373,105,92,115,282,169,295,30,147,273,242,119,320,76,105,277,262,237,267,283,288,281,315,6,134,0,82,277,189,107,120,254,302,209,283,276,314,285,382,134,188,68,107,380,203,378,6,355,194,16] [265,231,98,113,284,342,202,162,223,250,25,128,126,102,98,73,329,16,196,112,68,57,63,308,53,36,245,298,215,176,35,324,134,301,381,91,276,91,245,79,371,288,305,93,140,309,51,120,100,345,116] frob1 (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem coprime3 : IsCoprime (dense f) (frobeniusDifference 383 3) :=
  AperyFinite.Packed.coprime 3 f q3 [342,298,382,134,172,220,282,309,246,112,200,264,371,103,382,92,338,267,280,73,177,83,73,101,317,192,295,346,372,191,380,172,5,233,56,14,128,245,179,129,155,43,277,212,20,161,190,373,362,50] [207,252,150,343,372,201,357,214,26,161,297,354,353,127,41,56,222,164,351,212,27,124,167,283,52,341,148,163,68,138,248,239,25,52,33,278,46,141,213,344,15,78,142,85,238,371,187,114,31,350,354] frob3 (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem coprime17 : IsCoprime (dense f) (frobeniusDifference 383 17) :=
  AperyFinite.Packed.coprime 17 f q17 [228,141,140,377,288,295,266,73,160,138,59,110,58,162,57,86,305,360,161,190,43,218,313,78,353,42,378,63,152,374,331,23,312,311,56,272,61,286,211,365,16,72,214,261,189,300,143,248,237,220] [225,24,51,162,107,119,16,155,281,340,176,285,374,273,287,37,174,233,183,120,78,121,194,63,91,268,297,314,287,20,29,123,252,236,150,51,328,326,33,36,72,366,77,77,150,286,49,2,149,32,363] frob17 (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem irreducible : Irreducible (OMA.S_oeis_a005259.aperyPoly 51) := by
  apply apery_of_checks 383 51 f (by decide) (by decide +kernel) (by decide) divides
  intro d hd hlt hj
  have hdvd : d ∈ Nat.divisors 51 := Nat.mem_divisors.mpr ⟨hj,by decide⟩
  have cases : d = 1 ∨ d = 3 ∨ d = 17 ∨ d = 51 := by
    have nums : Nat.divisors 51 = {1,3,17,51} := by decide
    simpa only [nums,Finset.mem_insert,Finset.mem_singleton] using hdvd
  rcases cases with rfl | rfl | rfl | rfl
  · exact coprime1
  · exact coprime3
  · exact coprime17
  · omega

end AperyMatrix51

open Polynomial
namespace AperyResidual
open AperyBase

private abbrev red (m : ℕ) := Int.castRingHom (ZMod m)

theorem common_lift {p : ℕ} [Fact p.Prime] (Q g h : ℤ[X]) (hm : Q.Monic)
    (hg : Q.map (red p) ∣ g.map (red p)) (hh : Q.map (red p) ∣ h.map (red p)) :
    Q.map (red (p^2)) ∣ (g*h).map (red (p^2)) := by
  let π := Polynomial.mapRingHom (red (p^2))
  let ψ := AdjoinRoot.mk (Q.map (red (p^2)))
  have hQ : ψ (π Q) = 0 := AdjoinRoot.mk_self
  have lift_one (f : ℤ[X]) (hf : Q.map (red p) ∣ f.map (red p)) :
      ∃ k, ψ (π f) = ψ (π (C (p : ℤ))) * ψ (π k) := by
    rw [←modByMonic_eq_zero_iff_dvd (hm.map _), ←map_modByMonic _ hm] at hf
    have hd : C (p : ℤ) ∣ f %ₘ Q := by
      apply (C_dvd_iff_dvd_coeff ..).mpr
      intro i
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
      simpa only [red,coeff_map,eq_intCast,coeff_zero] using
        congrArg (fun z : (ZMod p)[X] => z.coeff i) hf
    obtain ⟨k,hk⟩ := hd
    have e := congrArg (fun t => ψ (π t)) (modByMonic_add_div f Q)
    rw [hk] at e
    exact ⟨k, by simpa only [map_add,map_mul,hQ,zero_mul,add_zero] using e.symm⟩
  obtain ⟨b,hb⟩ := lift_one g hg
  obtain ⟨c,hc⟩ := lift_one h hh
  have hc2 : π (C (p : ℤ)) ^ 2 = 0 := by
    have hz : (p:ZMod (p^2))^2 = 0 := by rw [←Nat.cast_pow, ZMod.natCast_self]
    change ((C (p:ℤ)).map (red (p^2)))^2=0
    simpa [red, ←C_pow] using congrArg (C : ZMod (p^2) →+* (ZMod (p^2))[X]) hz
  apply AdjoinRoot.mk_eq_zero.mp
  change ψ (π (g*h)) = 0
  rw [map_mul,map_mul,hb,hc]
  calc
    _ = ψ (π (C (p:ℤ)))^2 * (ψ (π b)*ψ (π c)) := by ring
    _ = 0 := by rw [←map_pow,hc2,map_zero,zero_mul]

private theorem ap_ne (R : Type*) [CommSemiring R] [Nontrivial R] (n : ℕ) : ap R n ≠ 0 := by
  intro h
  have z := congrArg (fun f : R[X] => f.coeff 0) h
  simp [ap_coeff] at z

/-- A factor smaller than an undivided power of one irreducible polynomial
    must divide the complementary polynomial. -/
theorem protected_block {K : Type*} [Field K] (u T G H : K[X]) (e : ℕ)
    (hi : Irreducible u) (prod : G*H=u^e*T) (gn : G≠0)
    (protected' : ¬(u∣G ∧ u∣H)) (small : G.natDegree < e*u.natDegree) : G∣T := by
  have hn : ¬u∣G := by
    intro div
    have huH : IsCoprime u H := hi.coprime_iff_not_dvd.mpr (fun du => protected' ⟨div,du⟩)
    have he : u^e ∣ G*H := prod ▸ dvd_mul_right _ _
    have dz : u^e ∣ G := huH.pow_left.dvd_of_dvd_mul_right he
    have size := natDegree_le_of_dvd dz gn
    rw [natDegree_pow] at size
    omega
  have hd : G∣u^e*T := prod ▸ dvd_mul_right _ _
  exact (hi.coprime_iff_not_dvd.mpr hn).symm.pow_right.dvd_of_dvd_mul_left hd

private theorem degree_reduced_factor {p n : ℕ} [Fact p.Prime] (g h : ℤ[X])
    (fac : ap ℤ n=g*h) (deg : (ap (ZMod p) n).natDegree=n) :
    (g.map (red p)).natDegree=g.natDegree := by
  have eq := congrArg (Polynomial.map (red p)) fac
  rw [ap_map,Polynomial.map_mul] at eq
  have nz := eq ▸ ap_ne (ZMod p) n
  have nz' := fac ▸ ap_ne ℤ n
  have sizes := congrArg Polynomial.natDegree eq
  rw [deg,natDegree_mul (left_ne_zero_of_mul nz) (right_ne_zero_of_mul nz)] at sizes
  have sizes' := congrArg Polynomial.natDegree fac
  rw [ap_deg,natDegree_mul (left_ne_zero_of_mul nz') (right_ne_zero_of_mul nz')] at sizes'
  have bg : (g.map (red p)).natDegree≤g.natDegree := natDegree_map_le
  have bh : (h.map (red p)).natDegree≤h.natDegree := natDegree_map_le
  omega

theorem small_divisor_complement {p n e : ℕ} [Fact p.Prime] (Q : ℤ[X])
    (T : (ZMod p)[X]) (hm : Q.Monic) (hi : Irreducible (Q.map (red p)))
    (coef : ap (ZMod p) n=(Q.map (red p))^e*T)
    (noSquare : ¬Q.map (red (p^2)) ∣ ap (ZMod (p^2)) n)
    (g h : ℤ[X]) (fac : ap ℤ n=g*h) (hs : g.natDegree < e*(Q.map (red p)).natDegree) :
    g.map (red p) ∣ T := by
  have eq := congrArg (Polynomial.map (red p)) fac
  rw [ap_map,Polynomial.map_mul] at eq
  apply protected_block _ _ _ _ e hi (eq.symm.trans coef)
    (left_ne_zero_of_mul (eq ▸ ap_ne (ZMod p) n)) _ (lt_of_le_of_lt natDegree_map_le hs)
  rintro ⟨gu,hu⟩
  apply noSquare
  rw [←ap_map (red (p^2)),fac]
  exact common_lift Q g h hm gu hu

theorem irreducible_of_two_protected {p q n e f : ℕ} [Fact p.Prime] [Fact q.Prime]
    (hn : 0<n) (A B : ℤ[X]) (T : (ZMod p)[X]) (U : (ZMod q)[X])
    (ma : A.Monic) (mb : B.Monic)
    (ia : Irreducible (A.map (red p))) (ib : Irreducible (B.map (red q)))
    (cp : ap (ZMod p) n=(A.map (red p))^e*T) (cq : ap (ZMod q) n=(B.map (red q))^f*U)
    (op : ¬A.map (red (p^2)) ∣ ap (ZMod (p^2)) n)
    (oq : ¬B.map (red (q^2)) ∣ ap (ZMod (q^2)) n)
    (dp : (ap (ZMod p) n).natDegree=n) (dq : (ap (ZMod q) n).natDegree=n)
    (bp : n/2 < e*(A.map (red p)).natDegree) (bq : n/2 < f*(B.map (red q)).natDegree)
    (ti : Irreducible T) (gap : U.natDegree<T.natDegree) :
    Irreducible (OMA.S_oeis_a005259.aperyPoly n) := by
  have un : U ≠ 0 := by
    intro hu
    rw [hu,mul_zero] at cq
    exact ap_ne (ZMod q) n cq
  have small (g h : ℤ[X]) (fac : ap ℤ n=g*h) (le : g.natDegree≤n/2) : IsUnit g := by
    have d₁ := small_divisor_complement A T ma ia cp op g h fac (le.trans_lt bp)
    have d₂ := small_divisor_complement B U mb ib cq oq g h fac (le.trans_lt bq)
    have gp := degree_reduced_factor g h fac dp
    have gq := degree_reduced_factor g h fac dq
    rcases ti.dvd_iff.mp d₁ with u|assoc
    · have degree := natDegree_eq_zero_of_isUnit u
      rw [gp] at degree
      have eq := eq_C_of_natDegree_eq_zero degree
      have dvd : C (g.coeff 0) ∣ ap ℤ n := by rw [fac,←eq]; exact dvd_mul_right _ _
      exact eq ▸ (isPrimitive_iff_isUnit_of_C_dvd.mp (ap_primitive n) _ dvd).map C
    · have ng : g.map (red p) ≠ 0 := by
        intro zg
        exact ti.ne_zero (by simpa only [zg,zero_dvd_iff] using d₁)
      have lower := natDegree_le_of_dvd assoc.dvd ng
      have upper := natDegree_le_of_dvd d₂ un
      omega
  have hnz := ap_ne ℤ n
  have hi : Irreducible (ap ℤ n) := by
    refine ⟨fun u => ?_, fun g h fac => ?_⟩
    · have z := natDegree_eq_zero_of_isUnit u
      rw [ap_deg] at z
      omega
    · have nz := fac ▸ hnz
      have size := congrArg Polynomial.natDegree fac
      rw [ap_deg,natDegree_mul (left_ne_zero_of_mul nz) (right_ne_zero_of_mul nz)] at size
      by_cases le : g.natDegree≤n/2
      · exact Or.inl (small g h fac le)
      · exact Or.inr (small h g (fac.trans (mul_comm _ _)) (by omega))
  have h := (IsPrimitive.Int.irreducible_iff_irreducible_map_cast (ap_primitive n)).mp hi
  rw [ap_map] at h
  simpa only [OMA.S_oeis_a005259.aperyPoly,ap,C_mul_X_pow_eq_monomial,mul_pow] using h

end AperyResidual

open Polynomial
namespace AperyExceptional

set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
theorem eval_1381 :
    (AperyBase.ap (ZMod (1381^2)) 1383).eval 345 = 1119991 := by
  rw [eval_fast]
  decide +kernel

end AperyExceptional

open Polynomial
namespace AperyExceptional

private abbrev S := ZMod (691^2)
private abbrev A := QuadraticAlgebra S (-96) (-1)
private def W : A := ⟨0,1⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem quad_eval_691 :
    (AperyBase.ap A 1383).eval W = ⟨272254,63572⟩ := by
  rw [eval_fast]
  decide +kernel

theorem quad_nondiv_691 :
    ¬ (X^2+X+96 : (ZMod (691^2))[X]) ∣ AperyBase.ap (ZMod (691^2)) 1383 := by
  have hw : aeval W (X^2+X+96 : S[X]) = 0 := by
    simp only [map_add,map_pow,aeval_X,map_ofNat]
    decide
  rintro ⟨d,hd⟩
  have e : aeval W (AperyBase.ap S 1383) = 0 := by rw [hd,map_mul,hw,zero_mul]
  rw [aeval_def, ← eval_map, AperyBase.ap_map, quad_eval_691] at e
  exact (by decide : (⟨272254,63572⟩ : A) ≠ 0) e

end AperyExceptional

open Polynomial
namespace AperyResidues
open AperyBase

private def B (n k : ℕ) := n.choose k * (n+k).choose k
private def next (n k b : ℕ) := b*(n-k)*(n+k+1)/(k+1)^2
private theorem update (n k : ℕ) : next n k (B n k) = B n (k+1) := by
  have eq : B n (k+1)*(k+1)^2 = B n k*(n-k)*(n+k+1) := by
    unfold B
    calc
      _ = (n.choose (k+1)*(k+1)) * (((n+k+1).choose (k+1))*(k+1)) := by
        rw [show n+(k+1)=n+k+1 by omega]; ring
      _ = _ := by rw [Nat.choose_succ_right_eq, ← Nat.add_one_mul_choose_eq]; ring
  rw [next,←eq,Nat.mul_div_cancel _ (by positivity)]

private def ck (p n : ℕ) (f : ℕ → ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | l+1,k,b => decide ((b%p)^2%p = f k) && ck p n f l (k+1) (next n k b)

private theorem spec {p n : ℕ} {f : ℕ → ℕ} (l k : ℕ)
    (h : ck p n f l k (B n k) = true) (j : ℕ) (hj : j < l) :
    ((B n (k+j)%p)^2)%p = f (k+j) := by
  induction l generalizing k j with
  | zero => omega
  | succ l ih =>
    rw [ck, Bool.and_eq_true, decide_eq_true_eq, update] at h
    cases j with
    | zero => simpa using h.1
    | succ j => simpa [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using ih (k+1) h.2 j (by omega)

private theorem atIndex {p n : ℕ} {f : ℕ → ℕ} (ok : ck p n f (n+1) 0 1 = true)
    (i : ℕ) (hi : i ≤ n) : (ap (ZMod p) n).coeff i = (f i : ZMod p) := by
  have h := spec (n+1) 0 (f:=f) (p:=p) (n:=n) (by simpa [B] using ok) i (by omega)
  simp only [Nat.zero_add] at h
  have v := congrArg (fun t : ℕ => (t : ZMod p)) h
  simpa [ap_coeff, B, Nat.cast_pow, Nat.cast_mul, ZMod.natCast_mod] using v

private def coeff1381 (j : ℕ) : ℕ := (if 0=j then 1 else 0)+(if 1=j then 36 else 0)+(if 2=j then 36 else 0)+(if 1381=j then 4 else 0)+(if 1382=j then 144 else 0)+(if 1383=j then 144 else 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
private theorem ok1381 : ck 1381 1383 coeff1381 1384 0 1 = true := by decide +kernel
private theorem sparse1381 : ap (ZMod 1381) 1383 = monomial 0 (1:ZMod 1381) + monomial 1 (36:ZMod 1381) + monomial 2 (36:ZMod 1381) + monomial 1381 (4:ZMod 1381) + monomial 1382 (144:ZMod 1381) + monomial 1383 (144:ZMod 1381) := by
  ext j
  by_cases hj : j ≤ 1383
  · rw [atIndex ok1381 j hj]
    simp only [coeff1381, Nat.cast_add, Nat.cast_ite, Nat.cast_ofNat, Nat.cast_zero,
      Nat.cast_one, coeff_add, coeff_monomial]
  · have h0 : 0 ≠ j := by omega
    have h1 : 1 ≠ j := by omega
    have h2 : 2 ≠ j := by omega
    have h1381 : 1381 ≠ j := by omega
    have h1382 : 1382 ≠ j := by omega
    have h1383 : 1383 ≠ j := by omega
    simp [ap_coeff, Nat.choose_eq_zero_of_lt (show 1383 < j by omega), coeff_monomial, coeff_one, Ne.symm h0, *]

private def coeff691 (j : ℕ) : ℕ := (if 0=j then 1 else 0)+(if 1=j then 4 else 0)+(if 691=j then 36 else 0)+(if 692=j then 144 else 0)+(if 1382=j then 36 else 0)+(if 1383=j then 144 else 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
private theorem ok691 : ck 691 1383 coeff691 1384 0 1 = true := by decide +kernel
private theorem sparse691 : ap (ZMod 691) 1383 = monomial 0 (1:ZMod 691) + monomial 1 (4:ZMod 691) + monomial 691 (36:ZMod 691) + monomial 692 (144:ZMod 691) + monomial 1382 (36:ZMod 691) + monomial 1383 (144:ZMod 691) := by
  ext j
  by_cases hj : j ≤ 1383
  · rw [atIndex ok691 j hj]
    simp only [coeff691, Nat.cast_add, Nat.cast_ite, Nat.cast_ofNat, Nat.cast_zero,
      Nat.cast_one, coeff_add, coeff_monomial]
  · have h0 : 0 ≠ j := by omega
    have h1 : 1 ≠ j := by omega
    have h691 : 691 ≠ j := by omega
    have h692 : 692 ≠ j := by omega
    have h1382 : 1382 ≠ j := by omega
    have h1383 : 1383 ≠ j := by omega
    simp [ap_coeff, Nat.choose_eq_zero_of_lt (show 1383 < j by omega), coeff_monomial, coeff_one, Ne.symm h0, *]
private instance : Fact (Nat.Prime 1381) := ⟨by norm_num⟩
private instance : Fact (Nat.Prime 691) := ⟨by norm_num⟩

theorem factor1381 : ap (ZMod 1381) 1383 =
    (X-C 345)^1381 * (C 4*(1+36*X+36*X^2)) := by
  rw [sparse1381, ← ZMod.expand_card]
  simp only [map_sub, expand_X, expand_C, ← C_mul_X_pow_eq_monomial]
  norm_num [C_ofNat]
  ring_nf
  norm_num
  have hz : (1381 : (ZMod 1381)[X]) = 0 := by
    simpa only [Nat.cast_ofNat] using (CharP.cast_eq_zero (ZMod 1381)[X] 1381)
  linear_combination (1+36*X+36*X^2)*hz

theorem factor691 : ap (ZMod 691) 1383 =
    (X^2+(X+C 96))^691 * (C 36*(1+4*X)) := by
  rw [sparse691, ← ZMod.expand_card]
  simp only [map_add, map_pow, expand_X, expand_C, ← C_mul_X_pow_eq_monomial]
  norm_num [C_ofNat]
  ring_nf
  norm_num
  have hz : (691 : (ZMod 691)[X]) = 0 := by
    simpa only [Nat.cast_ofNat] using (CharP.cast_eq_zero (ZMod 691)[X] 691)
  linear_combination (-5)*(1+4*X)*hz

end AperyResidues

open Polynomial
namespace AperyResidual
open AperyBase

private instance : Fact (Nat.Prime 1381) := ⟨by norm_num⟩
private instance : Fact (Nat.Prime 691) := ⟨by norm_num⟩

private noncomputable def lin1381 (R : Type*) [CommRing R] : R[X] := X-C 345
private noncomputable def quad691 (R : Type*) [CommRing R] : R[X] := X^2+(X+C 96)
private noncomputable def rem1381 : (ZMod 1381)[X] := C 4*(1+36*X+36*X^2)
private noncomputable def rem691 : (ZMod 691)[X] := C 36*(1+4*X)

private theorem rem1381_degree : rem1381.natDegree=2 := by unfold rem1381; compute_degree <;> decide
private theorem rem691_degree : rem691.natDegree=1 := by unfold rem691; compute_degree <;> decide
private theorem quad691_degree : (quad691 (ZMod 691)).natDegree=2 := by unfold quad691; compute_degree; decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
private theorem irreducible_rem1381 : Irreducible rem1381 := by
  have h0 : rem1381≠0 := by intro h; have d := rem1381_degree; rw [h,natDegree_zero] at d; omega
  apply (Polynomial.irreducible_iff_roots_eq_zero_of_degree_le_three (p:=rem1381)
    (by rw [rem1381_degree]) (by rw [rem1381_degree]; decide)).mpr
  apply Multiset.eq_zero_iff_forall_notMem.mpr
  intro x hx
  have h := (mem_roots h0).mp hx
  have ht : ∀ z : ZMod 1381, 4*(1+36*z+36*z^2)≠0 := by decide +kernel
  exact ht x (by simpa [rem1381, Polynomial.IsRoot,eval_ofNat] using h)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
private theorem irreducible_quad691 : Irreducible (quad691 (ZMod 691)) := by
  have h0 : quad691 (ZMod 691)≠0 := by
    intro h; have d := quad691_degree; rw [h,natDegree_zero] at d; omega
  apply (Polynomial.irreducible_iff_roots_eq_zero_of_degree_le_three (p:=quad691 (ZMod 691))
    (by rw [quad691_degree]) (by rw [quad691_degree]; decide)).mpr
  apply Multiset.eq_zero_iff_forall_notMem.mpr
  intro x hx
  have h := (mem_roots h0).mp hx
  have ht : ∀ z : ZMod 691, z^2+(z+96)≠0 := by decide +kernel
  exact ht x (by simpa [quad691,Polynomial.IsRoot] using h)

set_option maxRecDepth 30000 in
private theorem irreducible1383_of_residues
    (cp : ap (ZMod 1381) 1383=(X-C 345)^1381*(C 4*(1+36*X+36*X^2)))
    (cq : ap (ZMod 691) 1383=(X^2+(X+C 96))^691*(C 36*(1+4*X))) :
    Irreducible (OMA.S_oeis_a005259.aperyPoly 1383) := by
  change ap (ZMod 1381) 1383=(lin1381 _)^1381*rem1381 at cp
  change ap (ZMod 691) 1383=(quad691 _)^691*rem691 at cq
  have fL (m : ℕ) : (lin1381 ℤ).map (Int.castRingHom (ZMod m))=lin1381 (ZMod m) := by
    simp [lin1381,map_ofNat]
  have fQ (m : ℕ) : (quad691 ℤ).map (Int.castRingHom (ZMod m))=quad691 (ZMod m) := by
    simp [quad691,map_ofNat]
  have degL : (lin1381 (ZMod 1381)).natDegree=1 := natDegree_X_sub_C _
  have iz : Irreducible (lin1381 (ZMod 1381)) := irreducible_X_sub_C _
  have uz : rem691≠0 := by intro h; have d := rem691_degree; rw [h,natDegree_zero] at d; omega
  apply irreducible_of_two_protected (p:=1381) (q:=691) (e:=1381) (f:=691)
    (by decide) (lin1381 ℤ) (quad691 ℤ) rem1381 rem691
  · exact monic_X_sub_C _
  · unfold quad691; apply monic_X_pow_add; compute_degree; norm_num
  · rw [fL]; exact iz
  · rw [fQ]; exact irreducible_quad691
  · rw [fL]; exact cp
  · rw [fQ]; exact cq
  · rw [fL]
    rintro ⟨d,hd⟩
    have z : (ap (ZMod (1381^2)) 1383).eval 345=0 := by rw [hd,eval_mul]; simp [lin1381]
    rw [AperyExceptional.eval_1381] at z
    exact (by decide : (1119991:ZMod (1381^2)) ≠ 0) z
  · rw [fQ]
    simpa only [quad691, C_ofNat, add_assoc] using AperyExceptional.quad_nondiv_691
  · rw [cp,natDegree_mul (pow_ne_zero _ iz.ne_zero) irreducible_rem1381.ne_zero,
      natDegree_pow,degL,rem1381_degree]
  · rw [cq,natDegree_mul (pow_ne_zero _ irreducible_quad691.ne_zero) uz,
      natDegree_pow,quad691_degree,rem691_degree]
  · rw [fL,degL]; decide
  · rw [fQ,quad691_degree]; decide
  · exact irreducible_rem1381
  · rw [rem691_degree,rem1381_degree]; decide

set_option maxRecDepth 30000 in
theorem case1383 : Irreducible (OMA.S_oeis_a005259.aperyPoly 1383) :=
  irreducible1383_of_residues AperyResidues.factor1381 AperyResidues.factor691

end AperyResidual

open Polynomial
namespace AperySmall39
open AperyBase

private abbrev probe (p : ℕ) (f : ℕ → ℕ) := ∀ j : Fin 40,
    (((Nat.fast_choose 39 j : ZMod p)*(Nat.fast_choose (39+j) j : ZMod p))^2) = (f j : ZMod p)

private theorem atIndex {p : ℕ} {f : ℕ → ℕ} (ok : probe p f) (j : ℕ) (hj : j ≤ 39) :
    (ap (ZMod p) 39).coeff j = (f j : ZMod p) := by
  rw [ap_coeff,Nat.choose_eq_fast_choose]
  exact ok ⟨j,by omega⟩

private def coeff37 (j : ℕ) : ℕ := (if 0=j then 1 else 0)+(if 1=j then 36 else 0)+(if 2=j then 36 else 0)+(if 37=j then 4 else 0)+(if 38=j then 144 else 0)+(if 39=j then 144 else 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
private theorem ok37 : probe 37 coeff37 := by decide +kernel
private theorem sparse37 : ap (ZMod 37) 39 = monomial 0 (1:ZMod 37) + monomial 1 (36:ZMod 37) + monomial 2 (36:ZMod 37) + monomial 37 (4:ZMod 37) + monomial 38 (144:ZMod 37) + monomial 39 (144:ZMod 37) := by
  ext j
  by_cases hj : j ≤ 39
  · rw [atIndex ok37 j hj]
    simp only [coeff37, Nat.cast_add, Nat.cast_ite, Nat.cast_ofNat, Nat.cast_zero,
      Nat.cast_one, coeff_add, coeff_monomial]
  · have h0 : 0 ≠ j := by omega
    have h1 : 1 ≠ j := by omega
    have h2 : 2 ≠ j := by omega
    have h37 : 37 ≠ j := by omega
    have h38 : 38 ≠ j := by omega
    have h39 : 39 ≠ j := by omega
    simp [ap_coeff, Nat.choose_eq_zero_of_lt (show 39 < j by omega), coeff_monomial, coeff_one, Ne.symm h0, *]

private def coeff19 (j : ℕ) : ℕ := (if 0=j then 1 else 0)+(if 1=j then 4 else 0)+(if 19=j then 36 else 0)+(if 20=j then 144 else 0)+(if 38=j then 36 else 0)+(if 39=j then 144 else 0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
private theorem ok19 : probe 19 coeff19 := by decide +kernel
private theorem sparse19 : ap (ZMod 19) 39 = monomial 0 (1:ZMod 19) + monomial 1 (4:ZMod 19) + monomial 19 (36:ZMod 19) + monomial 20 (144:ZMod 19) + monomial 38 (36:ZMod 19) + monomial 39 (144:ZMod 19) := by
  ext j
  by_cases hj : j ≤ 39
  · rw [atIndex ok19 j hj]
    simp only [coeff19, Nat.cast_add, Nat.cast_ite, Nat.cast_ofNat, Nat.cast_zero,
      Nat.cast_one, coeff_add, coeff_monomial]
  · have h0 : 0 ≠ j := by omega
    have h1 : 1 ≠ j := by omega
    have h19 : 19 ≠ j := by omega
    have h20 : 20 ≠ j := by omega
    have h38 : 38 ≠ j := by omega
    have h39 : 39 ≠ j := by omega
    simp [ap_coeff, Nat.choose_eq_zero_of_lt (show 39 < j by omega), coeff_monomial, coeff_one, Ne.symm h0, *]
private instance : Fact (Nat.Prime 37) := ⟨by norm_num⟩
private instance : Fact (Nat.Prime 19) := ⟨by norm_num⟩

theorem factor37 : ap (ZMod 37) 39 =
    (X-C 9)^37 * (C 4*(1+36*X+36*X^2)) := by
  rw [sparse37, ← ZMod.expand_card]
  simp only [map_sub, expand_X, expand_C, ← C_mul_X_pow_eq_monomial]
  norm_num [C_ofNat]
  ring_nf
  norm_num
  have hz : (37 : (ZMod 37)[X]) = 0 := by
    simpa only [Nat.cast_ofNat] using (CharP.cast_eq_zero (ZMod 37)[X] 37)
  linear_combination (1+36*X+36*X^2)*hz

theorem factor19 : ap (ZMod 19) 39 =
    (X^2+(X+C 9))^19 * (C 36*(1+4*X)) := by
  rw [sparse19, ← ZMod.expand_card]
  simp only [map_add, map_pow, expand_X, expand_C, ← C_mul_X_pow_eq_monomial]
  norm_num [C_ofNat]
  ring_nf
  norm_num
  have hz : (19 : (ZMod 19)[X]) = 0 := by
    simpa only [Nat.cast_ofNat] using (CharP.cast_eq_zero (ZMod 19)[X] 19)
  linear_combination (-17)*(1+4*X)*hz


private theorem eval_37 : (ap (ZMod (37^2)) 39).eval 9 = 1258 := by
  rw [AperyExceptional.eval_fast]
  decide +kernel

private abbrev S := ZMod (19^2)
private abbrev A := QuadraticAlgebra S (-9) (-1)
private def W : A := ⟨0,1⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
theorem quad_eval_19 :
    (AperyBase.ap A 39).eval W = ⟨323,342⟩ := by
  rw [AperyExceptional.eval_fast]
  decide +kernel

theorem quad_nondiv_19 :
    ¬ (X^2+X+9 : (ZMod (19^2))[X]) ∣ AperyBase.ap (ZMod (19^2)) 39 := by
  have hw : aeval W (X^2+X+9 : S[X]) = 0 := by
    simp only [map_add,map_pow,aeval_X,map_ofNat]
    decide
  rintro ⟨d,hd⟩
  have e : aeval W (AperyBase.ap S 39) = 0 := by rw [hd,map_mul,hw,zero_mul]
  rw [aeval_def, ← eval_map, AperyBase.ap_map, quad_eval_19] at e
  exact (by decide : (⟨323,342⟩ : A) ≠ 0) e


private noncomputable def lin37 (R : Type*) [CommRing R] : R[X] := X-C 9
private noncomputable def quad19 (R : Type*) [CommRing R] : R[X] := X^2+(X+C 9)
private noncomputable def rem37 : (ZMod 37)[X] := C 4*(1+36*X+36*X^2)
private noncomputable def rem19 : (ZMod 19)[X] := C 36*(1+4*X)

private theorem rem37_degree : rem37.natDegree=2 := by unfold rem37; compute_degree <;> decide
private theorem rem19_degree : rem19.natDegree=1 := by unfold rem19; compute_degree <;> decide
private theorem quad19_degree : (quad19 (ZMod 19)).natDegree=2 := by unfold quad19; compute_degree; decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
private theorem irreducible_rem37 : Irreducible rem37 := by
  have h0 : rem37≠0 := by intro h; have d := rem37_degree; rw [h,natDegree_zero] at d; omega
  apply (Polynomial.irreducible_iff_roots_eq_zero_of_degree_le_three (p:=rem37)
    (by rw [rem37_degree]) (by rw [rem37_degree]; decide)).mpr
  apply Multiset.eq_zero_iff_forall_notMem.mpr
  intro x hx
  have h := (mem_roots h0).mp hx
  have ht : ∀ z : ZMod 37, 4*(1+36*z+36*z^2)≠0 := by decide +kernel
  exact ht x (by simpa [rem37, Polynomial.IsRoot,eval_ofNat] using h)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
private theorem irreducible_quad19 : Irreducible (quad19 (ZMod 19)) := by
  have h0 : quad19 (ZMod 19)≠0 := by
    intro h; have d := quad19_degree; rw [h,natDegree_zero] at d; omega
  apply (Polynomial.irreducible_iff_roots_eq_zero_of_degree_le_three (p:=quad19 (ZMod 19))
    (by rw [quad19_degree]) (by rw [quad19_degree]; decide)).mpr
  apply Multiset.eq_zero_iff_forall_notMem.mpr
  intro x hx
  have h := (mem_roots h0).mp hx
  have ht : ∀ z : ZMod 19, z^2+(z+9)≠0 := by decide +kernel
  exact ht x (by simpa [quad19,Polynomial.IsRoot] using h)

set_option maxRecDepth 30000 in
private theorem irreducible39_of_residues
    (cp : ap (ZMod 37) 39=(X-C 9)^37*(C 4*(1+36*X+36*X^2)))
    (cq : ap (ZMod 19) 39=(X^2+(X+C 9))^19*(C 36*(1+4*X))) :
    Irreducible (OMA.S_oeis_a005259.aperyPoly 39) := by
  change ap (ZMod 37) 39=(lin37 _)^37*rem37 at cp
  change ap (ZMod 19) 39=(quad19 _)^19*rem19 at cq
  have fL (m : ℕ) : (lin37 ℤ).map (Int.castRingHom (ZMod m))=lin37 (ZMod m) := by
    simp [lin37,map_ofNat]
  have fQ (m : ℕ) : (quad19 ℤ).map (Int.castRingHom (ZMod m))=quad19 (ZMod m) := by
    simp [quad19,map_ofNat]
  have degL : (lin37 (ZMod 37)).natDegree=1 := natDegree_X_sub_C _
  have iz : Irreducible (lin37 (ZMod 37)) := irreducible_X_sub_C _
  have uz : rem19≠0 := by intro h; have d := rem19_degree; rw [h,natDegree_zero] at d; omega
  apply AperyResidual.irreducible_of_two_protected (p:=37) (q:=19) (e:=37) (f:=19)
    (by decide) (lin37 ℤ) (quad19 ℤ) rem37 rem19
  · exact monic_X_sub_C _
  · unfold quad19; apply monic_X_pow_add; compute_degree; norm_num
  · rw [fL]; exact iz
  · rw [fQ]; exact irreducible_quad19
  · rw [fL]; exact cp
  · rw [fQ]; exact cq
  · rw [fL]
    rintro ⟨d,hd⟩
    have z : (ap (ZMod (37^2)) 39).eval 9=0 := by rw [hd,eval_mul]; simp [lin37]
    rw [eval_37] at z
    exact (by decide : (1258:ZMod (37^2)) ≠ 0) z
  · rw [fQ]
    simpa only [quad19, C_ofNat, add_assoc] using quad_nondiv_19
  · rw [cp,natDegree_mul (pow_ne_zero _ iz.ne_zero) irreducible_rem37.ne_zero,
      natDegree_pow,degL,rem37_degree]
  · rw [cq,natDegree_mul (pow_ne_zero _ irreducible_quad19.ne_zero) uz,
      natDegree_pow,quad19_degree,rem19_degree]
  · rw [fL,degL]; decide
  · rw [fQ,quad19_degree]; decide
  · exact irreducible_rem37
  · rw [rem19_degree,rem37_degree]; decide

set_option maxRecDepth 30000 in
theorem case39 : Irreducible (OMA.S_oeis_a005259.aperyPoly 39) :=
  irreducible39_of_residues factor37 factor19

end AperySmall39

theorem OMA.solution : OMA.R_oeis_a005259_R2_H3_R2.H3 := by
  intro n hn
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl
  · exact AperyShifted.case24
  · exact AperySmall39.case39
  · exact AperyShifted.case48
  · exact AperyMatrix51.irreducible
  · exact AperyResidual.case1383
