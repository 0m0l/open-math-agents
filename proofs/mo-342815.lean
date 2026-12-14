import OMAStatements.S_mo_342815
import Mathlib

open OMA.S_mo_342815 Finset
namespace Steen
abbrev R := ZMod 2

def K (n i : ℤ) : R :=
  if i < 0 then 0 else
    match n with
    | .ofNat m => (m.choose i.toNat : R)
    | .negSucc m => ((m + i.toNat).choose i.toNat : R)

lemma neg (n i : ℤ) (h : i < 0) : K n i = 0 := by simp [K,h]

lemma natK (n i : ℕ) : K n i = (n.choose i : R) := by
  simp [K]

lemma dup (x : R) : x + x = 0 := by revert x; decide

lemma cancel (x y : R) : x+y+x=y := by revert x y; decide

lemma pas (n i : ℤ) : K (n+1) i = K n i + K n (i-1) := by
  by_cases h : i < 0
  · rw [neg _ _ h, neg _ _ h, neg _ _ (by omega : i-1 < 0), add_zero]
  obtain ⟨j,rfl⟩ := Int.eq_ofNat_of_zero_le (le_of_not_gt h)
  cases j with
  | zero => cases n <;> simp [K] <;> split <;> rfl
  | succ j =>
    rw [show ((j+1:ℕ):ℤ)-1 = j by omega]
    cases n with
    | ofNat m =>
      change K (↑(m+1 : ℕ)) _ = K (↑m) _ + K (↑m) _
      rw [natK,natK,natK,Nat.choose_succ_succ,Nat.cast_add,add_comm]
    | negSucc m =>
      cases m with
      | zero => simp [K]; split_ifs <;> first | omega | decide
      | succ m =>
        rw [show Int.negSucc (m+1)+1 = Int.negSucc m by omega]
        simp [K, show ¬ (↑j : ℤ)+1 < 0 by omega, show ¬ (↑j : ℤ) < 0 by omega]
        rw [show m+1+(j+1) = m+(j+1)+1 by omega, Nat.choose_succ_succ,
          Nat.cast_add, show m+1+j = m+(j+1) by omega, cancel]

def F (n a b : ℤ) := K n b * K (n+b) a

lemma step (n a b : ℤ) : F (n+1) a b =
    F n a b + F n (a-1) b + F n a (b-1) + F n (a-2) (b-1) := by
  have hh : K (n+1+b) a = K (n+b) a + K (n+b) (a-1) := by
    rw [show n+1+b=n+b+1 by omega, pas]
  have hh' : K (n+1+b) a = K (n+(b-1)) a + K (n+(b-1)) (a-2) := by
    rw [hh]
    conv_lhs =>
      rw [show n+b=n+(b-1)+1 by omega, pas, pas _ (a-1), show a-1-1=a-2 by omega]
    rw [← add_assoc, add_assoc (K _ a) (K _ (a-1)) (K _ (a-1)), dup, add_zero]
  unfold F
  rw [pas n b, add_mul, hh]
  rw [← mul_add, add_assoc (_ * _) (_ * _) (_ * _), ← mul_add, ← hh, ← hh']

lemma key (z i : ℤ) :
    K (z+1) i + K z (i-2) = K (z+1) (i-1) + K z i := by
  rw [pas, pas z (i-1), show i-1-1=i-2 by omega]
  ac_rfl

def W (a b c : ℤ) := K (b-c-1) (a-2*c)

lemma shift (g : ℤ → R) (L : ℕ) (h : g 0 = 0) (e : g L = 0) :
    ∑ c ∈ range L, g c = ∑ c ∈ range L, g (↑c+1) := by
  have t := sum_range_succ' (fun c : ℕ => g c) L
  rw [sum_range_succ] at t
  simpa [e,h] using t

lemma transform (n : ℕ) (a b : ℤ) (L : ℕ) (hl : a < 2*(L:ℤ)) :
    F n a b = ∑ c ∈ range L, W a b c * F n (a+b-c) c := by
  induction n generalizing a b with
  | zero =>
    have zeroK (x : ℤ) : K 0 x = if x = 0 then 1 else 0 := by
      by_cases hx : x < 0
      · rw [neg _ _ hx, if_neg (by omega)]
      obtain ⟨j,rfl⟩ := Int.eq_ofNat_of_zero_le (le_of_not_gt hx)
      cases j <;> simp [K]; omega
    rw [sum_eq_single 0]
    · simp only [Nat.cast_zero, F, zero_add, sub_zero, zeroK]
      by_cases h : a+b=0
      · by_cases ha : a=0
        · subst a; simp at h; subst b; decide
        have hw : W a b 0 = 0 := by
          unfold W
          rw [show b-0-1= -a-1 by omega, mul_zero,sub_zero]
          by_cases hn : a < 0
          · exact neg _ _ hn
          obtain ⟨j,rfl⟩ := Int.eq_ofNat_of_zero_le (le_of_not_gt hn)
          cases j with
          | zero => simp at ha
          | succ j =>
            change (((j+1+(j+1)).choose (j+1) : ℕ) : R) = 0
            rw [show j+1+(j+1)=j+1+j+1 by omega,Nat.choose_succ_succ,
              Nat.choose_symm_of_eq_add (show j+1+j=j+1+j by rfl), Nat.cast_add,dup]
        simp [hw, show b ≠ 0 by omega]
      · by_cases hb : b=0
        · subst b; simp at h; simp [h,zeroK]
        simp [hb,h]
    · intro c _ hc
      simp [F,zeroK,hc]
    · intro hh
      simp at hh
      rw [show W a b (↑(0:ℕ)) = 0 from neg _ _ (by omega),zero_mul]
  | succ n ih =>
    push_cast
    let g := fun c : ℤ => W a b c * (F n (a+b-c) (c-1) + F n (a+b-c-2) (c-1))
    have sh := shift g L (by simp [g,F,neg _ (-1) (by decide)])
      (by unfold g W; rw [neg _ _ (by omega : a-2*(L:ℤ)<0),zero_mul])
    rw [step, ih a b hl, ih (a-1) b (by omega), ih a (b-1) hl, ih (a-2) (b-1) (by omega)]
    simp only [step ↑n, mul_add, sum_add_distrib]
    unfold g at sh
    simp only [mul_add,sum_add_distrib] at sh
    rw [add_assoc _ (∑ c ∈ range L, W a b c * F n (a+b-c) (c-1)) _, sh]
    simp only [← sum_add_distrib]
    apply sum_congr rfl
    intro c _
    have hk := key (b-c-1-1) (a-2*c)
    unfold W
    ring_nf at hk ⊢
    linear_combination -F n (-1+b-c+a) c * hk

def v (x : Bool) : R := if x then 1 else 0

lemma inj : Function.Injective v := by
  intro x y
  cases x <;> cases y <;> simp [v]

lemma va (x y : Bool) : v (x && y) = v x * v y := by revert x y; decide

lemma vs (l : ℕ) (f : ℕ → Bool) : v (f2Sum l f) = ∑ i ∈ range l, v (f i) := by
  have vx (x y : Bool) : v (xor x y) = v x + v y := by revert x y; decide
  induction l with
  | zero => simp [f2Sum,v]
  | succ l ih => rw [f2Sum,vx,ih,sum_range_succ]

lemma vc (m k : ℕ) : v (chooseMod2 m k) = (m.choose k : R) := by
  apply (ZMod.val_injective 2)
  unfold chooseMod2 v
  rw [ZMod.val_natCast]
  by_cases h : m.choose k % 2 = 1
  · rw [h]; decide
  rw [show m.choose k % 2 = 0 by omega]; decide

lemma luc (m k : ℕ) : ((m.choose k : ℕ) : R) =
    ((m%2).choose (k%2) : R) * ((m/2).choose (k/2) : R) := by
  rw [← Nat.cast_mul, ZMod.natCast_eq_natCast_iff]
  exact Choose.choose_modEq_choose_mod_mul_choose_div_nat

lemma vanish (r m k : ℕ) (h : ¬ 2^r ∣ k) : chooseMod2 (m*2^r) k = false := by
  apply inj
  rw [vc]
  change _ = 0
  induction r generalizing k with
  | zero => simp at h
  | succ r ih =>
    rw [pow_succ,← mul_assoc,luc,Nat.mul_mod_left,Nat.mul_div_cancel _ (by decide : 0<2)]
    by_cases hk : k%2=0
    · rw [ih (k/2) (by
        intro he
        apply h
        rw [pow_succ]
        simpa [show k/2*2=k by omega] using Nat.mul_dvd_mul_right he 2),mul_zero]
    rw [show k%2=1 by omega]
    simp

lemma pair (r m a b : ℕ) :
    v (chooseMod2 (m*2^r) b) * v (chooseMod2 ((m+b/2^r)*2^r) a) =
      F (↑(m*2^r : ℕ)) a b := by
  unfold F
  rw [← Int.natCast_add,natK,natK]
  by_cases h : 2^r ∣ b
  · rw [add_mul,Nat.div_mul_cancel h,vc,vc]
  have z := congrArg v (vanish r m b h)
  rw [vc] at z
  rw [vc,z]
  simp [v]

def alg (r : ℕ) : UnstableSteenrodPoly (2^r) where
  sq i m := chooseMod2 (m*2^r) i
  sq_vanish_not_dvd i m := vanish r m i
  sq_zero m := by simp [chooseMod2]
  sq_top m := by simp [chooseMod2]
  sq_excess i m h := by simp [chooseMod2,Nat.choose_eq_zero_of_lt h]
  cartan k x y := by
    apply inj
    rw [vs,vc,add_mul,Nat.add_choose_eq,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp [va,vc]
  adem a b m _ hab := by
    apply inj
    rw [vs,va,pair, transform _ _ _ (a/2+1) (by omega)]
    apply sum_congr rfl
    intro c hc
    simp only [mem_range] at hc
    rw [va,va,mul_assoc,pair,vc]
    unfold W
    rw [show (b:ℤ)-c-1=↑(b-c-1:ℕ) by omega,
      show (a:ℤ)-2*c=↑(a-2*c:ℕ) by omega,natK,
      show (a:ℤ)+b-c=↑(a+b-c:ℕ) by omega]

lemma ones (r k : ℕ) (h : k < 2^r) : chooseMod2 (2^r-1) k = true := by
  apply inj
  rw [vc]
  change _ = 1
  induction r generalizing k with
  | zero =>
    rw [show k=0 by simpa using h]
    simp
  | succ r ih =>
    rw [pow_succ] at h ⊢
    have hp : 0 < 2^r := by positivity
    rw [luc,show (2^r*2-1)%2=1 by omega,show (2^r*2-1)/2=2^r-1 by omega,ih _ (by omega)]
    rcases (show k%2=0 ∨ k%2=1 by omega) with e|e <;> simp [e]

lemma single (l i : ℕ) (f : ℕ → Bool) (hi : i < l)
    (h : ∀ j, j < l → j ≠ i → f j = false) : f2Sum l f = f i := by
  apply inj
  rw [vs,sum_eq_single_of_mem i (mem_range.mpr hi)]
  intro j hj ne
  rw [h j (mem_range.mp hj) ne]
  rfl

lemma obstruction {d : ℕ} (S : UnstableSteenrodPoly d) (i j : ℕ)
    (hi : 0 < i) (hij : i ≤ j) (hd : i+j=d) : chooseMod2 (j-1) i = false := by
  have H := S.adem i j 1 hi (by omega)
  have hz (k : ℕ) (hk : 0 < k) (hlt : k < d) : S.sq k 1 = false :=
    S.sq_vanish_not_dvd _ _ (fun h => (Nat.le_of_dvd hk h).not_gt hlt)
  have ht : S.sq d 1 = true := by simpa using S.sq_top 1
  rw [hz j (by omega) (by omega),single _ 0 _ (by omega)] at H
  · simpa [S.sq_zero,hd,ht] using H.symm
  intro c hc ne
  simp [hz c (by omega) (by omega)]

lemma wu (n i j : ℕ) (hj : 2 ≤ j) (hj' : j < 2*n) (hi : i ≤ j) :
    wuModKill n i j = (chooseMod2 (j-1) i && (i+j == 2*n)) := by
  unfold wuModKill
  rw [single _ i _ (by omega)]
  · by_cases h : i=0
    · subst i
      simp [bsoGenModKill,show (j == 0) = false by simp; omega,show (j == 2*n) = false by simp; omega]
    simp [bsoGenModKill,wuCoeff,h,Nat.sub_add_cancel hi,show (i+j == 0) = false by simp; omega,add_comm j i]
  intro c hc ne
  simp [bsoGenModKill,show i-c ≠ 0 by omega,show i-c ≠ 2*n by omega]

lemma power (d : ℕ) (hd : 1 ≤ d)
    (h : ∀ i j : ℕ, 0 < i → i < j → i+j=d → chooseMod2 (j-1) i = false) :
    ∃ r : ℕ, d=2^r := by
  obtain ⟨r,hr,hr'⟩ := exists_nat_pow_near hd (by decide : 1 < (2:ℕ))
  rw [pow_succ] at hr'
  refine ⟨r, by_contradiction fun ne => ?_⟩
  have H := h (d-2^r) (2^r) (by omega) (by omega) (by omega)
  rw [ones r _ (by omega)] at H
  contradiction

lemma result (d : ℕ) (hd : 1 ≤ d) :
    Nonempty (UnstableSteenrodPoly d) ↔ ∃ r : ℕ, d=2^r := by
  constructor
  · rintro ⟨S⟩
    exact power d hd fun i j hi hij => obstruction S i j hi hij.le
  rintro ⟨r,rfl⟩
  exact ⟨alg r⟩

lemma invariant (n : ℕ) (hn : 1 ≤ n) :
    IsWuInvariantKillIdeal n ↔ ∃ r : ℕ, 1 ≤ r ∧ 2*n=2^r := by
  constructor
  · intro H
    have p : ∃ r : ℕ, 2*n=2^r := by
      apply power _ (by omega)
      intro i j hi hij hd
      have t := H j i (by omega) (by omega) hij.le
      rw [wu n i j (by omega) (by omega) hij.le,hd] at t
      simpa using t
    obtain ⟨r,hr⟩ := p
    refine ⟨r,?_,hr⟩
    cases r with
    | zero => simp at hr
    | succ r => omega
  rintro ⟨r,_,hr⟩ j i hj hj' hi
  rw [wu n i j hj hj' hi]
  by_cases h : i+j=2*n
  · rw [obstruction (alg r) i j (by omega) hi (h.trans hr)]
    rfl
  rw [beq_eq_false_iff_ne.mpr h,Bool.and_false]

end Steen

theorem OMA.solution : type_of% @OMA.S_mo_342815.main := by
  refine ⟨Steen.result, Steen.invariant, by decide, ?_⟩
  rintro ⟨S⟩
  have h := Steen.obstruction S 2 4 (by decide) (by decide) rfl
  exact (by decide : chooseMod2 (4-1) 2 ≠ false) h
