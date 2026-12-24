import OMAStatements.S_mo_433126
import Mathlib

open OMA.S_mo_433126 PowerSeries

namespace Atlas
noncomputable section

abbrev P := PowerSeries ℤ

def rows (r : ℕ) : ℕ → ℕ → ℤ
  | 0 => fun _ => 1
  | n+1 => fun p => sumNat p (fun i => rows r n (i+r))

def A (r p : ℕ) : P := PowerSeries.mk fun n => rows r n p

lemma az (r : ℕ) : A r 0 = 1 := by
  ext n
  cases n <;> simp [A, rows, sumNat, coeff_one]

lemma step (r p : ℕ) : A r (p+1) = A r p + X * A r (p+r) := by
  ext n
  cases n with
  | zero =>
    rw [map_add, coeff_zero_eq_constantCoeff_apply (X * _), map_mul,
      constantCoeff_X, zero_mul, add_zero]
    simp [A, rows]
  | succ n =>
    rw [map_add, coeff_succ_X_mul]
    simp only [A, coeff_mk, rows, sumNat]

lemma nextA (r p : ℕ) : A r (p+1) = A r p * A r 1 := by
  ext n
  induction n generalizing p with
  | zero =>
    rw [coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply, map_mul]
    simp only [← coeff_zero_eq_constantCoeff_apply, A, coeff_mk, rows, one_mul]
  | succ n ih =>
    induction p with
    | zero => rw [az, one_mul]
    | succ p hp =>
      rw [step r (p+1), map_add, coeff_succ_X_mul, hp,
        show p+1+r = p+r+1 by omega, ih, step r p, add_mul, mul_assoc X,
        map_add, coeff_succ_X_mul]

def F (r : ℕ) := A r 1

lemma powers (r p : ℕ) : F r ^ p = A r p := by
  induction p with
  | zero => rw [pow_zero, az]
  | succ p ih => rw [pow_succ, ih, nextA]; rfl

lemma fixF (r : ℕ) : F r = 1 + X * F r ^ r := by
  rw [powers]
  simpa only [F, az, zero_add] using step r 0

lemma uniq (r : ℕ) (g : P) (h : g = 1 + X * g ^ r) : g = F r := by
  suffices ∀ n p : ℕ, coeff n (g ^ p) = coeff n (A r p) by
    ext n
    simpa [F] using this n 1
  intro n
  induction n with
  | zero =>
    have e : constantCoeff g = 1 := by
      simpa using congrArg constantCoeff h
    intro p
    rw [coeff_zero_eq_constantCoeff_apply, map_pow, e, one_pow]
    simp [A, rows]
  | succ n ih =>
    intro p
    induction p with
    | zero => rw [az, pow_zero]
    | succ p hp =>
      have e : g ^ (p+1) = g ^ p + X * g ^ (p+r) := by
        rw [pow_succ, pow_add]
        conv_lhs => rhs; rw [h]
        ring
      rw [e, step, map_add, map_add, coeff_succ_X_mul, coeff_succ_X_mul, hp, ih]

lemma bc (n k : ℕ) : binom n k = n.choose k := by
  induction n generalizing k with
  | zero => cases k <;> rfl
  | succ n ih => cases k <;> simp [binom, Nat.choose, ih]

lemma link (l n : ℕ) :
    ((l:ℤ)+1) * binom l n = ((n:ℤ)+1) * binom (l+1) (n+1) := by
  simp only [bc]
  rw [mul_comm ((n:ℤ)+1)]
  exact_mod_cast Nat.add_one_mul_choose_eq l n

lemma ran (r : ℕ) (hr : 1 ≤ r) (n p : ℕ) :
    ((p:ℤ)+r*n) * coeff n (F r ^ p) = p * (binom (p+r*n) n : ℤ) := by
  rw [powers]
  induction n generalizing p with
  | zero => simp [A, rows, binom]
  | succ n ih =>
    induction p with
    | zero => simp [az, coeff_one]
    | succ p hp =>
      have q := ih (p+r)
      have b := link (p+r*(n+1)) n
      rw [show p+r+r*n = p+r*(n+1) by ring] at q
      rw [step, map_add, coeff_succ_X_mul, show p+1+r*(n+1) = p+r*(n+1)+1 by omega]
      have pas : (binom (p+r*(n+1)+1) (n+1) : ℤ) =
          binom (p+r*(n+1)) n + (binom (p+r*(n+1)) (n+1) : ℤ) := by
        rw [binom, Nat.cast_add]
      push_cast at *
      apply mul_left_cancel₀ (show (p:ℤ)+r*(n+1) ≠ 0 by positivity)
      linear_combination (p+r*(n+1)+1)*hp + (p+r*(n+1)+1)*q +
        (-p*(p+r*(n+1)+1))*pas + r*b

lemma alt (r : ℕ) (hr : 1 ≤ r) (n p : ℕ) :
    ((p:ℤ)+1+r*n-n) * coeff n (F r ^ (p+1)) =
      (p+1:ℤ) * binom (p+r*n) n := by
  have e (l k : ℕ) : ((l:ℤ)+1-k)*binom (l+1) k = ((l:ℤ)+1)*binom l k := by
    cases k with
    | zero => simp [binom]
    | succ k =>
      have t := link l k
      rw [binom, Nat.cast_add] at t ⊢
      push_cast
      linear_combination t
  have h := ran r hr n (p+1)
  rw [show p+1+r*n = p+r*n+1 by omega] at h
  have q := e (p+r*n) n
  push_cast at h q
  apply mul_left_cancel₀ (show (p:ℤ)+1+r*n ≠ 0 by positivity)
  linear_combination (p+1+r*n-n)*h + (p+1)*q

def U (d : ℕ) : P := X * F (d+1) ^ d

lemma invU (d : ℕ) : (1-U d) * F (d+1) = 1 := by
  unfold U
  rw [sub_mul, one_mul, mul_assoc, ← pow_succ]
  exact sub_eq_of_eq_add (fixF _)

lemma eqU (d : ℕ) : U d * (1-U d)^d = X := by
  calc
    _ = X * ((1-U d)*F (d+1))^d := by rw [mul_pow]; unfold U; ring
    _ = X := by rw [invU, one_pow, mul_one]

lemma sqU (d : ℕ) : U (d+1) ^ 2 = U (d+1) - X * F (d+2) ^ d := by
  have h := congrArg (fun z : P => X * F (d+2)^d * z) (invU (d+1))
  change X * F (d+2)^d * ((1-U (d+1))*F (d+2)) = _ at h
  rw [show X * F (d+2)^d * ((1-U (d+1))*F (d+2)) = U (d+1)*(1-U (d+1)) by
    unfold U; rw [pow_succ]; ring, mul_one] at h
  linear_combination -h

lemma injectU (d : ℕ) (a b : P) (ha : constantCoeff a = 0)
    (hb : constantCoeff b = 0) (h : a*(1-a)^d = b*(1-b)^d) : a = b := by
  obtain ⟨w, hw⟩ : a-b ∣ (1-b)^d - (1-a)^d := by
    simpa only [show (1-b)-(1-a) = a-b by ring] using
      (Commute.all (1-b) (1-a)).sub_dvd_pow_sub_pow d
  have e : (a-b)*((1-a)^d-b*w) = 0 := by
    linear_combination h + b*hw
  rcases mul_eq_zero.mp e with t|t
  · exact sub_eq_zero.mp t
  · simpa [ha,hb] using congrArg constantCoeff t

def B : P := 2*U 2 - 3*U 2^2
def D : P := U 3 - 2*U 3^2

lemma formulaB (n : ℕ) :
    ((n:ℤ)+1)*(2*n+1)*coeff (n+1) B = 2*(binom (3*n) n : ℤ) := by
  have a := alt 3 (by decide) n 0
  have b := ran 3 (by decide) n 1
  have c := alt 3 (by decide) n 1
  norm_num at a b c
  rw [show B = 3*(X*F 3) - X*F 3^2 by
    unfold B; rw [sqU 1]; norm_num [U]; ring]
  rw [show (3:P) = C 3 by simp, map_sub, coeff_C_mul, coeff_succ_X_mul, coeff_succ_X_mul]
  apply mul_left_cancel₀ (show (2:ℤ) ≠ 0 by decide)
  linear_combination 4*a + 2*(2*n+1)*b - (2*n+1)*c

lemma formulaD (n : ℕ) :
    ((n:ℤ)+1)*(3*n+2)*coeff (n+1) D = 2*(binom (4*n+1) n : ℤ) := by
  have a := alt 4 (by decide) n 1
  have b := ran 4 (by decide) n 2
  have c := alt 4 (by decide) n 2
  rw [Nat.add_comm (4*n)]
  norm_num at a b c
  rw [show D = 2*(X*F 4^2) - X*F 4^3 by
    unfold D; rw [sqU 2]; norm_num [U]; ring]
  rw [show (2:P) = C 2 by simp, map_sub, coeff_C_mul, coeff_succ_X_mul, coeff_succ_X_mul]
  apply mul_left_cancel₀ (show (6:ℤ) ≠ 0 by decide)
  linear_combination 6*a + 3*(3*n+2)*b - 2*(3*n+2)*c

def T : P := rescale 3 (F 2)
def V : P := X*T^2
def M : P := T*(1-V)

lemma eqT : T = 1 + 3*V := by
  have e := congrArg (rescale (3:ℤ)) (fixF 2)
  rw [map_add, map_one, map_mul, rescale_X, map_pow] at e
  simpa [T,V,mul_assoc] using e

lemma eqM : 3*M = 4*T-T^2 := by
  unfold M
  linear_combination T*eqT

lemma formulaM (n : ℕ) :
    ((n:ℤ)+1)*(n+2)*coeff n M = 2*3^n*(binom (2*n) n : ℤ) := by
  have a := alt 2 (by decide) n 0
  have b := ran 2 (by decide) n 1
  have c := alt 2 (by decide) n 1
  norm_num at a b c
  have h := congrArg (coeff n) eqM
  rw [show (3:P) = C 3 by simp, show (4:P) = C 4 by simp,
    coeff_C_mul, map_sub, coeff_C_mul, T, ← map_pow, coeff_rescale, coeff_rescale] at h
  apply mul_left_cancel₀ (show (3:ℤ) ≠ 0 by decide)
  linear_combination (n+1)*(n+2)*h + 6*3^n*a + 2*(n+1)*3^n*b - (n+1)*3^n*c

def seq (f : P) : FPS := fun n => coeff n f
def ps (f : FPS) : P := PowerSeries.mk f

lemma back (f : P) : ps (seq f) = f := by ext; simp [ps,seq]

lemma eq (f g : FPS) : FPSEq f g ↔ ps f = ps g := by
  constructor
  · intro h; rw [funext h]
  · intro h n; simpa [ps] using congrArg (coeff n) h

lemma one : ps (fpsConst 1) = 1 := by
  ext n; cases n <;> simp [ps, fpsConst, coeff_one]

lemma xx : ps fpsX = X := by
  ext n; match n with
  | 0 | 1 | _+2 => simp [ps, fpsX, coeff_X]

lemma plus (f g : FPS) : ps (fpsAdd f g) = ps f + ps g := by
  ext; simp [ps,fpsAdd]

lemma minus (f g : FPS) : ps (fpsSub f g) = ps f - ps g := by
  ext; simp [ps,fpsSub]

lemma scale (c : ℤ) (f : FPS) : ps (fpsScale c f) = C c * ps f := by
  ext; rw [coeff_C_mul]; simp [ps,fpsScale]

lemma shift (f : FPS) : ps (fpsShift f) = X * ps f := by
  ext n
  cases n with
  | zero => rw [coeff_zero_eq_constantCoeff_apply (X*_ ), map_mul]; simp [ps,fpsShift]
  | succ n => simp [ps,fpsShift,coeff_succ_X_mul]

lemma sums (n : ℕ) (f : FPS) : sumNat n f = ∑ i ∈ Finset.range n, f i := by
  induction n <;> simp_all [sumNat, Finset.sum_range_succ]

lemma times (f g : FPS) : ps (fpsMul f g) = ps f * ps g := by
  ext n
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp [ps,fpsMul,sums]

lemma pow (f : FPS) (p : ℕ) : ps (fpsPow f p) = ps f ^ p := by
  induction p with
  | zero => rw [fpsPow, one, pow_zero]
  | succ p ih => rw [fpsPow, times, ih, pow_succ]

lemma cp (f : FPS) (p n : ℕ) : fpsPow f p n = coeff n (ps f ^ p) := by
  rw [← pow]; simp [ps]

lemma comp (f g : FPS) (z : P) (h : ps g = X*z)
    (hz : HasSubst (X*z)) :
    ps (fpsComp f g) = substAlgHom hz (ps f) := by
  ext n
  rw [coe_substAlgHom, coeff_subst' hz, finsum_eq_sum_of_support_subset _
    (s := Finset.range (n+1))]
  · simp only [ps, coeff_mk, fpsComp, sums, cp, smul_eq_mul]
    unfold ps at h
    rw [h]
  · intro i hi
    simp only [Finset.mem_coe, Finset.mem_range]
    by_contra! hn
    exact hi (by dsimp only; rw [mul_pow, coeff_X_pow_mul', if_neg (by omega), smul_zero])

lemma compose : ps (fpsComp (seq B) (fpsShift (fpsPow (seq M) 2))) = M-1 := by
  have hz : HasSubst (X*M^2) := HasSubst.of_constantCoeff_zero' (by simp)
  rw [comp _ _ (M^2) (by rw [shift,pow,back]) hz, back]
  let L : P →ₐ[ℤ] P := substAlgHom hz
  have hx : L X = X*M^2 := substAlgHom_X hz
  have hu : L (U 2) = V := by
    apply injectU 2
    · simp [U,hx]
    · simp [V]
    · rw [← map_one L, ← map_sub, ← map_pow, ← map_mul, eqU,hx,map_one]
      unfold M V
      ring
  change L (2*U 2-3*U 2^2) = _
  rw [map_sub,map_mul,map_mul,map_pow,hu]
  rw [map_ofNat, map_ofNat]
  unfold M
  rw [eqT]
  ring

def rhs (m : FPS2) (n k : ℕ) : ℤ :=
  (match k with
   | 0 => 0
   | j+1 => sumNat (n+1) fun i =>
       sumNat (j+1) fun l => m i l * m (n-i) (j-l)) +
  sumNat (2*n+1-k) (fun j => m n (k+j))

def cat : FPS2
  | 0, 0 => 1
  | 0, _+1 => 0
  | _+1, 0 => 0
  | n+1, k+1 => rhs (fun i j => if _h : i ≤ n then cat i j else 0) n k
termination_by n _ => n

lemma congrR {f g : FPS2} {n : ℕ} (h : ∀ i, i ≤ n → ∀ j, f i j = g i j) (k : ℕ) :
    rhs f n k = rhs g n k := by
  unfold rhs
  rw [show f n = g n from funext (h n le_rfl)]
  cases k with
  | zero => rfl
  | succ k =>
    dsimp only
    congr 1
    rw [sums,sums]
    apply Finset.sum_congr rfl
    intro i hi
    have e := Finset.mem_range.mp hi
    rw [funext (h i (by omega)), funext (h (n-i) (by omega))]

lemma recCat (n k : ℕ) : cat (n+1) (k+1) = rhs cat n k := by
  rw [cat]
  apply congrR
  intro i hi j
  simp [hi]

lemma support (n k : ℕ) (h : 2*n < k) : cat n k = 0 := by
  induction n using Nat.strong_induction_on generalizing k with
  | h n ih =>
    match n,k with
    | 0,k+1 => rw [cat]
    | n+1,k+2 =>
      rw [recCat]
      dsimp only [rhs]
      rw [show 2*n+1-(k+1) = 0 by omega, sumNat, add_zero, sums]
      apply Finset.sum_eq_zero
      intro i hi
      have ei := Finset.mem_range.mp hi
      rw [sums]
      apply Finset.sum_eq_zero
      intro j hj
      have ej := Finset.mem_range.mp hj
      by_cases t : 2*i < j
      · rw [ih i (by omega) j t,zero_mul]
      · rw [ih (n-i) (by omega) (k-j) (by omega),mul_zero]
    | _,0 => omega
    | _+1,1 => omega

lemma uniqueCat (m : FPS2) (h : IsTutteCatalytic m) (n k : ℕ) : m n k = cat n k := by
  induction n using Nat.strong_induction_on generalizing k with
  | h n ih =>
    match n,k with
    | 0,0 => rw [h.2.1,cat]
    | 0,k+1 => rw [h.1 _ _ (by omega),cat]
    | n+1,0 => rw [h.2.2.1,cat]
    | n+1,k+1 =>
      rw [recCat,h.2.2.2]
      exact congrR (fun i hi => ih i (by omega)) k

def tab (n k : ℕ) : ℤ :=
  let t : List (List ℤ) := [[1],[0,1,1],[0,2,2,3,2],[0,9,9,11,10,10,5],
    [0,54,54,63,58,55,45,35,14],[0,378,378,432,400,377,321,266,196,126,42]]
  ((t[n]?.getD [])[k]?).getD 0

set_option maxHeartbeats 2000000 in
lemma tableRec (n k : ℕ) (hn : n < 5) (hk : k < 2*(n+1)) :
    tab (n+1) (k+1) = rhs tab n k := by
  interval_cases n <;> interval_cases k <;> decide +kernel

lemma agree (n : ℕ) (hn : n ≤ 5) (k : ℕ) : cat n k = tab n k := by
  induction n using Nat.strong_induction_on generalizing k with
  | h n ih =>
    by_cases hk : 2*n < k
    · rw [support n k hk]
      have z (l : List ℤ) (e : l.length ≤ k) : 0 = l[k]?.getD 0 := by
        rw [List.getElem?_eq_none e]; rfl
      unfold tab
      interval_cases n <;> apply z <;> norm_num <;> omega
    match n,k with
    | 0,0 => rw [cat]; rfl
    | 0,_+1 => omega
    | n+1,0 =>
      rw [cat]
      have hn' : n ≤ 4 := by omega
      interval_cases n <;> decide
    | n+1,k+1 =>
      rw [recCat,tableRec n k (by omega) (by omega)]
      exact congrR (fun i hi => ih i (by omega) (by omega)) k

lemma small (n : ℕ) (hn : n ≤ 5) : catalyticTotal cat n = seq M n := by
  unfold catalyticTotal seq
  rw [funext (agree n hn)]
  apply mul_left_cancel₀ (show ((n:ℤ)+1)*(n+2) ≠ 0 by positivity)
  rw [formulaM]
  interval_cases n <;> decide +kernel

lemma zeroU (d : ℕ) : seq (U d) 0 = 0 := by
  simp [seq,coeff_zero_eq_constantCoeff_apply,U]

lemma onlyU (d : ℕ) (u : FPS) (h : u 0 = 0)
    (e : FPSEq (fpsMul u (fpsPow (fpsSub (fpsConst 1) u) d)) fpsX) :
    FPSEq u (seq (U d)) := by
  rw [eq,times,pow,minus,one,xx] at e
  rw [eq,back]
  apply injectU d
  · rw [← coeff_zero_eq_constantCoeff_apply]; simp [ps,h]
  · simp [U]
  · rw [e,eqU]

end
end Atlas

open Atlas

theorem OMA.solution : type_of% @OMA.S_mo_433126.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro r hr
    refine ⟨seq (F r), ?_, ?_, ?_⟩
    · rw [Atlas.eq,plus,one,shift,Atlas.pow,back,← fixF r]
    · intro g h
      rw [Atlas.eq,plus,one,shift,Atlas.pow] at h
      rw [Atlas.eq,back]
      exact uniq r _ h
    · intro p n
      rw [cp,back]
      push_cast
      exact ran r hr n p
  · refine ⟨seq T,seq M,?_,?_,?_,?_,?_⟩
    · rw [Atlas.eq,plus,one,shift,scale,Atlas.pow,back]
      norm_num
      rw [mul_left_comm]
      exact eqT
    · rw [Atlas.eq,scale,minus,scale,Atlas.pow,back,back]
      simpa using eqM
    · intro n
      push_cast
      exact formulaM n
    · exact ⟨cat, ⟨support, by rw [cat], fun n => by rw [cat], recCat⟩, uniqueCat, small⟩
    · refine ⟨seq (U 2),seq B,zeroU 2,?_,onlyU 2,?_,?_,?_⟩
      · rw [Atlas.eq,times,Atlas.pow,minus,one,back,xx,eqU]
      · rw [Atlas.eq,minus,scale,scale,Atlas.pow,back,back]
        norm_num [B]
      · intro n hn
        cases n with
        | zero => omega
        | succ n =>
          rw [show 2*(n+1)-1 = 2*n+1 by omega, show 3*(n+1)-3 = 3*n by omega,
            Nat.add_sub_cancel]
          push_cast
          exact formulaB n
      · rw [Atlas.eq,plus,one,back,compose]
        ring
  · refine ⟨seq (U 3),seq D,zeroU 3,?_,onlyU 3,?_,?_⟩
    · rw [Atlas.eq,times,Atlas.pow,minus,one,back,xx,eqU]
    · rw [Atlas.eq,minus,scale,Atlas.pow,back,back]
      norm_num [D]
    · intro n
      push_cast
      exact formulaD n
