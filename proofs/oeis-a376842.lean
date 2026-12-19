import OMAStatements.S_oeis_a376842
import Mathlib

open OMA.S_oeis_a376842
namespace OMA.Aux376842
instance primeFive : Fact (Nat.Prime 5) := ⟨by decide⟩
def delta (n k : ℕ) := tet n (k+1) - tet n k
def val (p n k : ℕ) := padicValNat p (delta n k)
lemma tet_pos {n : ℕ} (hn : 2  ≤  n) (k : ℕ) : 0 < tet n k := by
  induction k with
  | zero => simp [tet]
  | succ k ih => exact pow_pos (by omega) _
lemma tet_lt {n : ℕ} (hn : 2  ≤  n) (k : ℕ) : tet n k < tet n (k+1) := by
  induction k with
  | zero => simpa [tet] using (show 1 < n by omega)
  | succ k ih => exact Nat.pow_lt_pow_right (by omega) ih
lemma dpos {n : ℕ} (hn : 2  ≤  n) (k : ℕ) : 0 < delta n k := Nat.sub_pos_of_lt (tet_lt hn k)
lemma delta_step {n : ℕ} (hn : 2  ≤  n) (k : ℕ) :
    delta n (k+1) = n^(tet n k) * (n^delta n k-1) := by
  unfold delta
  change n^(tet n (k+1)) - n^(tet n k) = _
  have h : tet n (k+1) = tet n k + (tet n (k+1)-tet n k) := by have := tet_lt hn k; omega
  conv_lhs => rw [h,pow_add]
  rw [Nat.mul_sub,Nat.mul_one]
lemma delta_zero (n : ℕ) : delta n 0 = n-1 := by simp [delta,tet]
lemma st_eq (n k : ℕ) : stableDigits n k = min (val 2 n k) (val 5 n k) := rfl
lemma pow_expansion (P c u : ℕ) : ∃ w, (1+P*c)^u = 1+P*(u*c+P*w) := by
  induction u with
  | zero => exact ⟨0,by simp⟩
  | succ u ih =>
    obtain ⟨w,hw⟩ := ih
    exact ⟨w+u*c*c+P*w*c,by rw [pow_succ,hw]; ring⟩
lemma raise_one (p s c : ℕ) (hs : 2  ≤  s ∨ (p=5 ∧ 1  ≤  s)) :
    ∃ w, (1+p^s*c)^p = 1+p^(s+1)*w ∧ w ≡ c [MOD p] := by
  by_cases h : 2  ≤  s
  · obtain ⟨j,rfl⟩ : ∃ j, s=j+2 := ⟨s-2,by omega⟩
    obtain ⟨w,hw⟩ := pow_expansion (p^(j+2)) c p
    refine ⟨c + p * (p^j*w),?_,by simp [Nat.ModEq]⟩
    rw [hw]; ring
  · obtain ⟨rfl,hh⟩ := hs.resolve_left h
    have : s=1 := by omega
    subst s
    refine ⟨c+5*(2*c^2+10*c^3+25*c^4+25*c^5),?_,by simp [Nat.ModEq]⟩
    ring
lemma raise_many (p s c d u : ℕ) (hs : 2  ≤  s ∨ (p=5 ∧ 1  ≤  s)) :
    ∃ w, (1+p^s*c)^(p^d*u) = 1+p^(s+d)*w ∧ w ≡ c*u [MOD p] := by
  have H (d : ℕ) : ∃ w, (1+p^s*c)^(p^d) = 1+p^(s+d)*w ∧ w ≡ c [MOD p] := by
    induction d with
    | zero => exact ⟨c,by simp,Nat.ModEq.refl _⟩
    | succ d ih =>
      obtain ⟨v,hv,hv'⟩ := ih
      obtain ⟨w,hw,hw'⟩ := raise_one p (s+d) v (by rcases hs with hh | ⟨rfl,hh⟩ <;> omega)
      exact ⟨w,by rw [pow_succ, pow_mul,hv,hw]; congr 2 <;> omega,hw'.trans hv'⟩
  obtain ⟨v,hv,hv'⟩ := H d
  obtain ⟨w,hw⟩ := pow_expansion (p^(s+d)) v u
  refine ⟨u*v+p^(s+d)*w,by rw [pow_mul,hv,hw],?_⟩
  have hpos : 0 < s+d := by rcases hs with h | ⟨_,h⟩ <;> omega
  have hzero : p^(s+d)*w ≡ 0 [MOD p] := Nat.modEq_zero_iff_dvd.mpr
    (dvd_mul_of_dvd_left (dvd_pow_self p (by omega : s+d≠0)) _)
  simpa only [add_zero,mul_comm c] using (hv'.mul_left u).add hzero
lemma split_val {p x : ℕ} [Fact p.Prime] (hx : x ≠ 0) :
    ∃ u, x=p^(padicValNat p x)*u ∧ ¬ p ∣ u := by
  obtain ⟨u,hu⟩ := pow_padicValNat_dvd (p:=p) (n:=x)
  refine ⟨u,hu,?_⟩
  rintro ⟨z,rfl⟩
  apply pow_succ_padicValNat_not_dvd (p:=p) hx
  exact ⟨z,by calc
    x = p^padicValNat p x*(p*z) := hu
    _ = p^(padicValNat p x + 1)*z := by ring⟩
lemma val_of_mul {p x u k : ℕ} [Fact p.Prime] (hx : x≠0) (hh : x=p^k*u) (hu : ¬ p∣u) :
    padicValNat p x = k := by
  have hp := (Fact.out : p.Prime)
  have hu' : u≠0 := by intro h; simp [h] at hu
  rw [hh,padicValNat.mul (pow_ne_zero _ hp.ne_zero) hu',padicValNat.pow,padicValNat.self hp.one_lt,
    padicValNat.eq_zero_of_not_dvd hu]; simp
lemma decimal_unit {n s u : ℕ} (hs : 2  ≤  s) (hn : n=1+10^s*u) (hu2 : ¬ 2∣u) (hu5 : ¬ 5∣u) (k : ℕ) :
    ∃ w, delta n k=10^((k+1)*s)*w ∧ w ≡ u^(k+1) [MOD 10] := by
  have hs' : 0 < s := by omega
  have hu : 0 < u := by omega
  have hn' : 2  ≤  n := by rw [hn]; have := pow_pos (by decide : 0 < 10) s; nlinarith
  have hn10 : n ≡ 1 [MOD 10] := by
    have hh : 10^s*u ≡ 0 [MOD 10] := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left (dvd_pow_self _ (by omega : s≠0)) _)
    simpa only [hn,add_zero] using hh.add_left 1
  induction k with
  | zero => exact ⟨u,by simp [delta_zero,hn],by simp [Nat.ModEq]⟩
  | succ k ih =>
    obtain ⟨v,hv,hv'⟩ := ih
    obtain ⟨w,hw,hw'⟩ := raise_many 10 s u ((k+1)*s) v (Or.inl hs)
    refine ⟨n^(tet n k)*w,?_,?_⟩
    · rw [← hn] at hw
      rw [delta_step hn',hv,hw]; simp only [Nat.add_sub_cancel_left]
      have he : s + (k+1)*s = (k+1+1)*s := by ring
      rw [he]; ring
    · have hm := (hn10.pow (tet n k)).mul (hw'.trans (hv'.mul_left u))
      simpa only [one_pow,one_mul,pow_succ u (k+1),mul_comm u] using hm
lemma balanced {n s u : ℕ} (hs : 2  ≤  s) (hn : n=1+10^s*u) (hu2 : ¬ 2∣u) (hu5 : ¬ 5∣u) :
    ∃ b, FirstStable n b ∧ compressDigits (phaseDigit n b) (phaseDigit n (b+1))
      (phaseDigit n (b+2)) (phaseDigit n (b+3)) ∈ conjecturedSet := by
  have H (k : ℕ) := decimal_unit (k:=k) hs hn hu2 hu5
  have Hs (k : ℕ) : stableDigits n k = (k+1)*s := by
    obtain ⟨w,hw,hm⟩ := H k
    have hlen (p : ℕ) [Fact p.Prime] (hp : p=2 ∨ p=5) (hu : ¬ p∣u) : val p n k = (k+1)*s := by
      have hwp : ¬ p∣w := by
        have hd : p∣10 := by rcases hp with rfl | rfl <;> decide
        have hmod := hm.of_dvd hd
        exact fun h => hu ((Fact.out : p.Prime).dvd_of_dvd_pow ((hmod.dvd_iff (dvd_refl p)).mp h))
      have hwp0 : w ≠ 0 := by rintro rfl; simp at hwp
      have hp' : padicValNat p 10 = 1 := by
        rcases hp with rfl | rfl
        · exact val_of_mul (u:=5) (by decide) (by decide) (by decide)
        · exact val_of_mul (u:=2) (by decide) (by decide) (by decide)
      unfold val
      rw [hw,padicValNat.mul (by positivity) hwp0,padicValNat.pow,hp',padicValNat.eq_zero_of_not_dvd hwp]; simp
    rw [st_eq,hlen 2 (Or.inl rfl) hu2,hlen 5 (Or.inr rfl) hu5,min_self]
  have sp1 : speed n 1 = 2*s := by simp [speed,Hs]
  have sp (k : ℕ) (hk : 2  ≤  k) : speed n k = s := by
    have hk' : k-1+1=k := by omega
    rw [speed,if_neg (by omega),Hs,Hs,hk',Nat.add_mul,one_mul]; omega
  refine ⟨2,⟨⟨by decide,fun k hk => (sp k hk).trans (sp 2 le_rfl).symm⟩,?_⟩,?_⟩
  · intro b ⟨hb,hh⟩; by_contra! hb'; have : b=1 := by omega
    subst b; have he := hh 2 (by decide); rw [sp 2 le_rfl,sp1] at he; omega
  · have dig (k : ℕ) : phaseDigit n k = (10-(u%10)^(k+1)%10)%10 := by
      obtain ⟨w,hw,hm⟩ := H k
      unfold phaseDigit; change (10 - (delta n k / 10 ^ stableDigits n k)%10)%10=_
      rw [Hs,hw,Nat.mul_div_cancel_left _ (by positivity)]
      exact congrArg (fun v => (10-v)%10) (hm.trans ((Nat.mod_modEq u 10).pow (k+1)).symm)
    have hr : u%10=1 ∨ u%10=3 ∨ u%10=7 ∨ u%10=9 := by omega
    rcases hr with hr | hr | hr | hr <;> simp only [dig,hr] <;> decide
def unit (p n k : ℕ) := delta n k / p^(val p n k)
lemma unit_spec {p n : ℕ} [Fact p.Prime] (hn : 2  ≤  n) (k : ℕ) :
    delta n k=p^(val p n k)*unit p n k ∧ ¬p∣unit p n k := by
  obtain ⟨u,hu,hu'⟩ := split_val (p:=p) (dpos hn k).ne'
  have H : unit p n k=u := by
    unfold unit; change delta n k / p ^ padicValNat p (delta n k) = _
    conv_lhs => lhs; rw [hu]
    exact Nat.mul_div_cancel_left _ (pow_pos (Fact.out : p.Prime).pos _)
  exact ⟨by rw [H]; exact hu,by rwa [H]⟩
lemma tet_mod_odd {n : ℕ} (hn : n%2=1) (k : ℕ) : tet n k % 2 = 1 := by
  cases k with
  | zero => rfl
  | succ k => rw [tet,Nat.pow_mod,hn,one_pow]; decide
lemma tet_four_odd {n : ℕ} (hn : n%2=1) (k : ℕ) : tet n (k+1) ≡ n [MOD 4] := by
  have hsq : n^2 ≡ 1 [MOD 4] := by
    change n^2%4=1
    rw [Nat.pow_mod]; have h : n%4=1 ∨ n%4=3 := by omega
    rcases h with h | h <;> rw [h] <;> decide
  have ht := tet_mod_odd hn k
  obtain ⟨v,hv⟩ : ∃ v, tet n k = 2*v+1 := ⟨tet n k/2,by omega⟩
  rw [tet,hv,pow_succ,pow_mul]
  simpa only [one_pow,one_mul] using (hsq.pow v).mul_right n
lemma tet_four_even {n : ℕ} (hn : 2  ≤  n) (he : n%2=0) (k : ℕ) : 4 ∣ tet n (k+2) := by
  have htwo : 2  ≤  tet n (k+1) := by have := tet_pos hn k; have := tet_lt hn k; omega
  obtain ⟨v,hv⟩ : 2∣n := Nat.dvd_of_mod_eq_zero he
  change 4 ∣ n^(tet n (k+1))
  exact dvd_trans (show 4 ∣ n^2 by exact ⟨v^2,by rw [hv]; ring⟩) (pow_dvd_pow n htwo)
lemma four_delta_odd {n : ℕ} (hn : 2  ≤  n) (ho : n%2=1) (k : ℕ) : 4 ∣ delta n (k+1) := by
  have h := (tet_four_odd ho (k+1)).trans (tet_four_odd ho k).symm
  exact (Nat.modEq_iff_dvd' (tet_lt hn (k+1)).le).mp h.symm
lemma four_delta_even {n : ℕ} (hn : 2  ≤  n) (he : n%2=0) (k : ℕ) : 4 ∣ delta n (k+2) :=
  Nat.dvd_sub (tet_four_even hn he (k+1)) (tet_four_even hn he k)
lemma scale {p n e s c j u : ℕ} (hn : 2  ≤  n) (k : ℕ) (hs : 2  ≤  s ∨ (p=5 ∧ 1  ≤  s))
    (hbase : n^e=1+p^s*c) (hd : delta n k=e*(p^j*u)) :
    ∃ w, delta n (k+1)=p^(s+j)*w ∧ w ≡ n^(tet n k)*(c*u) [MOD p] := by
  obtain ⟨w,hw,hw'⟩ := raise_many p s c j u hs
  rw [← hbase] at hw
  exact ⟨n^(tet n k)*w,by rw [delta_step hn,hd,pow_mul,hw]; simp; ring,hw'.mul_left _⟩
def s5 (n : ℕ) := padicValNat 5 (n^4-1)
def c5 (n : ℕ) := (n^4-1)/5^(s5 n)
lemma data5 {n : ℕ} (hn : 2  ≤  n) (hp : ¬5∣n) :
    0 < s5 n ∧ n^4=1+5^(s5 n)*c5 n ∧ ¬5∣c5 n := by
  have hgt : 1 < n^4 := one_lt_pow₀ (by omega) (by decide)
  have h5 : 5∣n^4-1 := by
    have hh : n^4%5=1 := by
      rw [Nat.pow_mod]; have h : n%5=1 ∨ n%5=2 ∨ n%5=3 ∨ n%5=4 := by omega
      rcases h with h | h | h | h <;> rw [h] <;> decide
    omega
  obtain ⟨v,hv,hv'⟩ := split_val (p:=5) (show n^4-1≠0 by omega)
  have hc : c5 n=v := by
    unfold c5; rw [show n^4-1=5^(s5 n)*v from hv]; exact Nat.mul_div_cancel_left _ (by positivity)
  refine ⟨Nat.pos_of_ne_zero ((dvd_iff_padicValNat_ne_zero (p:=5) (n:=n^4-1) (by omega)).mp h5),?_,by rwa [hc]⟩
  rw [hc]; change n^4=1+5^padicValNat 5 (n^4-1)*v; omega
lemma next5 {n : ℕ} (hn : 2  ≤  n) (hp : ¬5∣n) (k : ℕ) (he : 4∣delta n k) :
    val 5 n (k+1) = val 5 n k+s5 n ∧
    unit 5 n (k+1)*4 ≡ n^(tet n k)*c5 n*unit 5 n k [MOD 5] := by
  obtain ⟨hg,HB,hc⟩ := data5 hn hp
  obtain ⟨v,hv⟩ := he
  have hv0 : v≠0 := by have := dpos hn k; omega
  obtain ⟨u,hu,hu'⟩ := split_val (p:=5) hv0
  have hj : val 5 n k = padicValNat 5 v := by
    unfold val; rw [hv,padicValNat.mul (by decide) hv0,padicValNat.eq_zero_of_not_dvd (by decide : ¬5∣4),zero_add]
  have HU : unit 5 n k = 4*u := by
    unfold unit; rw [hj,hv]
    conv_lhs => lhs; rw [hu]
    rw [show 4*(5^(padicValNat 5 v)*u)=5^(padicValNat 5 v)*(4*u) by ring,Nat.mul_div_cancel_left _ (by positivity)]
  obtain ⟨w,hw,hw'⟩ := scale hn k (Or.inr ⟨rfl,hg⟩) HB (hv.trans (congrArg (4*·) hu))
  have hnu : ¬ 5 ∣ n^(tet n k)*(c5 n*u) := by
    intro h; rcases Nat.prime_five.dvd_mul.mp h with hh | hh
    · exact hp (Nat.prime_five.dvd_of_dvd_pow hh)
    · exact (Nat.prime_five.dvd_mul.mp hh).elim hc hu'
  have hwu : ¬ 5∣w := fun h => hnu ((hw'.dvd_iff (dvd_refl 5)).mp h)
  have hv' : val 5 n (k+1)=s5 n+padicValNat 5 v := val_of_mul (dpos hn _).ne' hw hwu
  have H : unit 5 n (k+1)=w := by unfold unit; rw [hv',hw,Nat.mul_div_cancel_left _ (by positivity)]
  refine ⟨by omega,?_⟩
  rw [H,HU]; convert hw'.mul_right 4 using 1 <;> ring

lemma power_val {p s c m : ℕ} [Fact p.Prime] (hs : 2 ≤ s ∨ (p=5 ∧ 1 ≤ s)) (hc : ¬p∣c)
    (hm : m≠0) : padicValNat p ((1+p^s*c)^m-1) = s+padicValNat p m := by
  obtain ⟨u,hu,hu'⟩ := split_val (p:=p) hm
  obtain ⟨w,hw,hw'⟩ := raise_many p s c (padicValNat p m) u hs
  rw [← hu] at hw
  have hwu : ¬p∣w := fun h => ((Fact.out : p.Prime).dvd_mul.mp ((hw'.dvd_iff (dvd_refl p)).mp h)).elim hc hu'
  have H : (1+p^s*c)^m-1=p^(s+padicValNat p m)*w := by omega
  exact val_of_mul (by rw [H]; exact mul_ne_zero (pow_ne_zero _ (Fact.out : p.Prime).ne_zero) (fun hz => hwu (hz ▸ dvd_zero _))) H hwu
lemma valstep_unit {p n : ℕ} [Fact p.Prime] (hn : 2 ≤ n) (hp : ¬p∣n) (k : ℕ) :
    val p n (k+1) = padicValNat p (n^(delta n k)-1) := by
  have h : 1 < n^(delta n k) := one_lt_pow₀ (by omega) (dpos hn k).ne'
  unfold val; rw [delta_step hn,padicValNat.mul (pow_ne_zero _ (by omega)) (by omega),
    padicValNat.pow,padicValNat.eq_zero_of_not_dvd hp,mul_zero,zero_add]
lemma valstep_nonunit {p n : ℕ} [Fact p.Prime] (hn : 2 ≤ n) (hp : p∣n) (k : ℕ) :
    val p n (k+1)=tet n k*padicValNat p n := by
  have hs : 1 < n^(delta n k) := one_lt_pow₀ (by omega) (dpos hn k).ne'
  have hd := hp.trans (dvd_pow_self n (dpos hn k).ne')
  have H : ¬p∣n^(delta n k)-1 := by
    intro h; have := Nat.dvd_sub hd h
    rw [show n^delta n k-(n^delta n k-1)=1 by omega] at this
    exact (Fact.out : p.Prime).not_dvd_one this
  unfold val; rw [delta_step hn,padicValNat.mul (pow_ne_zero _ (by omega)) (by omega),padicValNat.pow,padicValNat.eq_zero_of_not_dvd H,add_zero]
def start2 (n : ℕ) := padicValNat 2 (n-1)
def s2 (n : ℕ) := padicValNat 2 (n^2-1)-1
lemma odd2 {n : ℕ} (hn : 2 ≤ n) (ho : n%2=1) :
    0 < start2 n ∧ 2 ≤ s2 n ∧ ∀ k, val 2 n k=start2 n+k*s2 n := by
  have hsq : 1 < n^2 := one_lt_pow₀ (by omega) (by decide)
  have h8 : 2^3 ∣ n^2-1 := by
    have h : n^2%8=1 := by
      rw [Nat.pow_mod]; have H : n%8=1 ∨ n%8=3 ∨ n%8=5 ∨ n%8=7 := by omega
      rcases H with H | H | H | H <;> rw [H] <;> decide
    omega
  have hs := (padicValNat_dvd_iff_le (by omega : n^2-1≠0)).mp h8
  have hodd : ¬2∣n := by omega
  obtain ⟨c,hc,hc'⟩ := split_val (p:=2) (by omega : n^2-1≠0)
  have H : n^2=1+2^padicValNat 2 (n^2-1)*c := by omega
  refine ⟨Nat.pos_of_ne_zero ((dvd_iff_padicValNat_ne_zero (p:=2) (by omega : n-1≠0)).mp (by omega)),by unfold s2; omega,?_⟩
  intro k; induction k with
  | zero => simp [val,delta_zero,start2]
  | succ k ih =>
    have hd : 2∣delta n k := by have := tet_mod_odd ho k; have := tet_mod_odd ho (k+1); unfold delta; omega
    obtain ⟨u,hu⟩ := hd
    have hune : u≠0 := by have := dpos hn k; omega
    have hval : val 2 n k=1+padicValNat 2 u := by unfold val; rw [hu,padicValNat.mul (by decide) hune,padicValNat.self (by decide)]
    rw [valstep_unit hn hodd,hu,pow_mul,H,power_val (Or.inl (by omega)) hc' hune, Nat.succ_mul]
    unfold s2 at *; omega
lemma init5_le {n : ℕ} (hn : 2 ≤ n) (hp : ¬5∣n) :
    val 5 n 1  ≤  s5 n + padicValNat 5 (n-1) := by
  obtain ⟨hs,hbase,hc⟩ := data5 hn hp
  rw [valstep_unit hn hp 0,delta_zero]
  have hh := power_val (Or.inr ⟨rfl,hs⟩) hc (m:=n-1) (by omega)
  rw [← hbase, ← pow_mul] at hh
  rw [← hh]
  apply (padicValNat_dvd_iff_le (p:=5) (by have := one_lt_pow₀ (a:=n) (n:=4*(n-1)) (by omega) (by omega); omega)).mp
  exact (pow_padicValNat_dvd (p:=5)).trans (Nat.pow_sub_one_dvd_pow_sub_one n (dvd_mul_left _ _))
lemma init5_one {n : ℕ} (hn : 2 ≤ n) (hp : 5∣n-1) :
    s5 n = padicValNat 5 (n-1) ∧ val 5 n 1=2*s5 n := by
  have hp' : ¬5∣n := by omega
  let d := padicValNat 5 (n-1)
  have hd : 0 < d := Nat.pos_of_ne_zero ((dvd_iff_padicValNat_ne_zero (by omega : n-1≠0)).mp hp)
  obtain ⟨c,hc,hc'⟩ := split_val (p:=5) (by omega : n-1≠0)
  have he : n=1+5^d*c := by dsimp [d]; omega
  have H (k : ℕ) (hk : k≠0) : padicValNat 5 (n^k-1)=d+padicValNat 5 k := by
    conv_lhs => rw [he]; exact power_val (Or.inr ⟨rfl,hd⟩) hc' hk
  have hs : s5 n=d := by unfold s5; rw [H 4 (by decide),padicValNat.eq_zero_of_not_dvd (by decide : ¬5∣4),add_zero]
  rw [hs,valstep_unit hn hp' 0,delta_zero,H (n-1) (by omega)]; dsimp [d]; omega

noncomputable def tag (n k : ℕ) := delta n k / 10^(stableDigits n k)
lemma tag_data {n : ℕ} (hn : 2 ≤ n) (k : ℕ) :
    delta n k=10^(stableDigits n k)*tag n k ∧ tag n k≠0 ∧
    val 2 n k=stableDigits n k+padicValNat 2 (tag n k) ∧
    val 5 n k=stableDigits n k+padicValNat 5 (tag n k) := by
  let d := stableDigits n k
  have h2 : 2^d∣delta n k := (padicValNat_dvd_iff_le (dpos hn k).ne').mpr (min_le_left ..)
  have h5 : 5^d∣delta n k := (padicValNat_dvd_iff_le (dpos hn k).ne').mpr (min_le_right ..)
  have hc : Nat.Coprime (2^d) (5^d) := ((show Nat.Coprime 2 5 by decide).pow_left _).pow_right _
  have H := hc.mul_dvd_of_dvd_of_dvd h2 h5
  rw [← mul_pow] at H
  have h : delta n k=10^d*tag n k := (Nat.mul_div_cancel' H).symm
  have ht : tag n k≠0 := by intro hz; rw [hz,mul_zero] at h; exact (dpos hn k).ne' h
  refine ⟨h,ht,?_,?_⟩
  · have hh : padicValNat 2 10=1 := val_of_mul (u:=5) (by decide) (by decide) (by decide)
    unfold val; conv_lhs => rw [h,padicValNat.mul (by positivity) ht,padicValNat.pow,hh,mul_one]
  · have hh : padicValNat 5 10=1 := val_of_mul (u:=2) (by decide) (by decide) (by decide)
    unfold val; conv_lhs => rw [h,padicValNat.mul (by positivity) ht,padicValNat.pow,hh,mul_one]
def good (n : ℕ) := ∃ b, FirstStable n b ∧
  compressDigits (phaseDigit n b) (phaseDigit n (b+1)) (phaseDigit n (b+2)) (phaseDigit n (b+3)) ∈ conjecturedSet
lemma good2 {n b : ℕ} (hn : 2 ≤ n) (hb : FirstStable n b) (h : ∀ k, b ≤ k → val 2 n k < val 5 n k) : good n := by
  have H (k : ℕ) (hk : b ≤ k) : phaseDigit n k=5 := by
    obtain ⟨_,ht,h2,h5⟩ := tag_data hn k
    have hh := h k hk
    have he : stableDigits n k=val 2 n k := min_eq_left hh.le
    have hnot : ¬2∣tag n k := fun hd => ((dvd_iff_padicValNat_ne_zero ht).mp hd) (by omega)
    have hdiv : 5∣tag n k := dvd_of_one_le_padicValNat (by omega)
    change (10-tag n k%10)%10=5; omega
  refine ⟨b,hb,?_⟩
  rw [H _ le_rfl,H _ (by omega),H _ (by omega),H _ (by omega)]; decide
def showDigit (z : ZMod 5) : ℕ := (10-(6*z.val)%10)%10
lemma good5 {n b : ℕ} (hn : 2 ≤ n) (hp : ¬5∣n) (hb : FirstStable n b)
    (hlt : ∀ k, b ≤ k → val 5 n k < val 2 n k)
    (hfour : ∀ k, b ≤ k → 4∣delta n k)
    (hconst : ∀ k, b ≤ k → n^(tet n k) ≡ n^(tet n b) [MOD 5]) : good n := by
  let z (k : ℕ) : ZMod 5 := tag n k
  have H (k : ℕ) (hk : b ≤ k) : unit 5 n k=2^(val 5 n k)*tag n k ∧ z k≠0 ∧ phaseDigit n k=showDigit (z k) := by
    obtain ⟨hu,ht,h2,h5⟩ := tag_data hn k
    have hl := hlt k hk
    have he : stableDigits n k=val 5 n k := min_eq_right hl.le
    have hone : ¬5∣tag n k := fun hd => ((dvd_iff_padicValNat_ne_zero ht).mp hd) (by omega)
    have htwo : 2∣tag n k := dvd_of_one_le_padicValNat (by omega)
    refine ⟨?_,(ZMod.natCast_eq_zero_iff _ _).not.mpr hone,?_⟩
    · rw [he] at hu; unfold unit; conv_lhs => lhs; rw [hu]
      rw [show 10^(val 5 n k)*tag n k=5^(val 5 n k)*(2^(val 5 n k)*tag n k) by rw [← mul_assoc,← mul_pow]; norm_num,
        Nat.mul_div_cancel_left _ (by positivity)]
    · change (10-tag n k%10)%10=(10-(6*((tag n k:ZMod 5).val))%10)%10
      rw [ZMod.val_natCast]; omega
  let C : ZMod 5 := (n^(tet n b)*c5 n : ℕ)
  let D : ZMod 5 := (2:ZMod 5)^(s5 n)*4
  have hD : D≠0 := mul_ne_zero (pow_ne_zero _ (by decide)) (by decide)
  have hC : C≠0 := (ZMod.natCast_eq_zero_iff _ _).not.mpr (by
    intro hh; rcases Nat.prime_five.dvd_mul.mp hh with h₁ | h₂
    · exact hp (Nat.prime_five.dvd_of_dvd_pow h₁)
    · exact (data5 hn hp).2.2 h₂)
  have hrec (k : ℕ) (hk : b ≤ k) : z (k+1) = C/D*z k := by
    obtain ⟨hv,hmod⟩ := next5 hn hp k (hfour k hk)
    rw [(H _ (by omega)).1,(H k hk).1,hv,pow_add] at hmod
    have hf := (ZMod.natCast_eq_natCast_iff _ _ _).mpr hmod
    have he := (ZMod.natCast_eq_natCast_iff _ _ _).mpr (hconst k hk)
    push_cast at hf he
    rw [he] at hf
    have hcancel : (2:ZMod 5)^(val 5 n k) * (D * z (k+1)) =
        2^(val 5 n k)*(C*z k) := by
      dsimp [D,C,z]; push_cast; linear_combination hf
    have hh := mul_left_cancel₀ (pow_ne_zero (val 5 n k) (by decide : (2:ZMod 5)≠0)) hcancel
    field_simp; linear_combination hh
  have table : ∀ (x m : ZMod 5), x≠0 → m≠0 →
      compressDigits (showDigit x) (showDigit (m*x)) (showDigit (m*(m*x))) (showDigit (m*(m*(m*x)))) ∈ conjecturedSet := by decide +kernel
  refine ⟨b,hb,?_⟩
  simp only [(H b le_rfl).2.2,(H (b+1) (by omega)).2.2,(H (b+2) (by omega)).2.2,(H (b+3) (by omega)).2.2]
  rw [hrec (b+2) (by omega),hrec (b+1) (by omega),hrec b le_rfl]
  exact table _ _ (H _ le_rfl).2.1 (div_ne_zero hC hD)
lemma lock {n s L : ℕ} (hs : 0 < s) (V : ℕ → ℕ)
    (hl : ∀ k, L ≤ k → V (k+1)=V k+s) (hev : ∃ T, ∀ k, T ≤ k → stableDigits n k = V k) :
    ∃ b, FirstStable n b ∧ speed n b=s ∧
      ∀ k, 1 ≤ k → L ≤ k → b ≤ k+1 → stableDigits n k=V k := by
  classical
  obtain ⟨T,hT⟩ := hev
  let t := max T L + 2
  have hey (k : ℕ) (hk : t ≤ k) : speed n k=s := by
    have hh : k-1+1=k := by dsimp [t] at hk; omega
    rw [speed,if_neg (by dsimp [t] at hk; omega),hT _ (by dsimp [t] at hk; omega),hT _ (by dsimp [t] at hk; omega),
      ← hh,hl (k-1) (by dsimp [t] at hk; omega),hh]; omega
  have ex : ∃ b, StableFrom n b := ⟨t,by dsimp [t]; omega,fun k hk => (hey k hk).trans (hey t le_rfl).symm⟩
  let b := Nat.find ex
  have hb : StableFrom n b := Nat.find_spec ex
  have hspeed : speed n b=s := (hb.2 (max b t) (le_max_left ..)).symm.trans (hey _ (le_max_right ..))
  refine ⟨b,⟨hb,fun h hh => Nat.find_min' ex hh⟩,hspeed,?_⟩
  intro k hk hL hbk
  have H (j : ℕ) : stableDigits n (k+j)+V k=V (k+j)+stableDigits n k := by
    induction j with
    | zero => simp [Nat.add_comm]
    | succ j ih =>
      have hy := (hb.2 (k+j+1) (by omega)).trans hspeed
      rw [speed,if_neg (by omega)] at hy
      rw [Nat.add_sub_cancel] at hy
      have hstep := hl (k+j) (by omega)
      simp only [Nat.add_assoc] at hstep ih hy ⊢
      omega
  have hh := H T
  rw [hT (k+T) (by omega)] at hh; omega
lemma linear_eq (V : ℕ → ℕ) (L s : ℕ) (h : ∀ k, L ≤ k → V (k+1)=V k+s) (k : ℕ) :
    V (L+k)=V L+k*s := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.add_succ,h _ (by omega),ih,Nat.succ_mul]; omega
lemma win_linear {n s t : ℕ} (V F : ℕ → ℕ)
    (hS : ∀ k, stableDigits n k=min (V k) (F k)) (hV : ∀ k, 1 ≤ k → V (k+1)=V k+s)
    (hF : ∀ k, 1 ≤ k → F (k+1)=F k+t) (hs : 0 < s) (ht : s < t ∨ (s=t ∧ V 1 < F 1))
    (hinit : s < max (V 1) (F 1)) :
    ∃ b, FirstStable n b ∧ ∀ k, b ≤ k → V k < F k := by
  have general (k : ℕ) (hk : 1 ≤ k) (ha : V 1+(k-1)*s < F 1+(k-1)*t) : V k < F k := by
    have hv := linear_eq V 1 s hV (k-1); have hf := linear_eq F 1 t hF (k-1)
    rw [show 1+(k-1)=k by omega] at hv hf; omega
  have ev : ∃ T, ∀ k, T ≤ k → stableDigits n k=V k := by
    refine ⟨V 1+2,fun k hk => ?_⟩
    rw [hS,min_eq_left]; exact (general k (by omega) (by
      rcases ht with ht | ⟨rfl,hle⟩
      · have hh := Nat.mul_le_mul_left (k-1) (show s+1 ≤ t by omega); rw [Nat.mul_add,Nat.mul_one] at hh; omega
      · omega)).le
  obtain ⟨b,hb,hbs,hl⟩ := lock hs V hV ev
  refine ⟨b,hb,?_⟩; intro k hk
  have hbpos := hb.1.1
  rcases ht with hlt | ⟨rfl,hlt⟩
  · by_cases he : k=1
    · have : b=1 := by omega
      subst k; subst b; rw [speed,if_pos rfl,hS] at hbs
      have := hl 1 le_rfl le_rfl (by omega); rw [hS] at this
      omega
    · have hh : 1 ≤ k-1 := by omega
      have h := hl (k-1) hh hh (by omega); rw [hS] at h
      have h1 := hF (k-1) hh; have h2 := hV (k-1) hh
      rw [show k-1+1=k by omega] at h1 h2; omega
  · exact general k (by omega) (by omega)

lemma pow4mod {n : ℕ} (hn : 2 ≤ n) (hp : ¬5∣n) {a b : ℕ} (hab : a ≡ b [MOD 4]) :
    n^a ≡ n^b [MOD 5] := by
  have hs := (data5 hn hp).1
  have H : n^4 ≡ 1 [MOD 5] := by
    have h := (data5 hn hp).2.1
    exact (Nat.modEq_iff_dvd' (by have := one_lt_pow₀ (a:=n) (n:=4) (by omega) (by decide); omega)).mpr
      (show 5∣n^4-1 by rw [h,Nat.add_sub_cancel_left]; exact dvd_mul_of_dvd_left (dvd_pow_self _ hs.ne') _) |>.symm
  have hh (a : ℕ) : n^a ≡ n^(a%4) [MOD 5] := by
    conv_lhs => rw [← Nat.mod_add_div a 4,pow_add,pow_mul]
    simpa only [one_pow,mul_one] using (H.pow (a/4)).mul_left (n^(a%4))
  have he : a%4=b%4 := hab
  exact (hh a).trans (he ▸ (hh b).symm)
lemma odd_good {n : ℕ} (hn : 2 ≤ n) (ho : n%2=1) (hp : ¬5∣n) : good n := by
  obtain ⟨h0,h2,hf2⟩ := odd2 hn ho
  have h5 := (data5 hn hp).1
  have h2' (k : ℕ) (_ : 1 ≤ k) : val 2 n (k+1)=val 2 n k+s2 n := by rw [hf2,hf2,Nat.add_mul,one_mul]; omega
  have hd4 (k : ℕ) (hk : 1 ≤ k) : 4∣delta n k := by obtain ⟨j,rfl⟩ : ∃ j,k=j+1 := ⟨k-1,by omega⟩; exact four_delta_odd hn ho j
  have h5' (k : ℕ) (hk : 1 ≤ k) := (next5 hn hp k (hd4 k hk)).1
  have hz : val 2 n 1 = start2 n + s2 n := by simpa using hf2 1
  by_cases hlt : s2 n < s5 n ∨ (s2 n=s5 n ∧ val 2 n 1 < val 5 n 1)
  · obtain ⟨b,hb,hmin⟩ := win_linear (val 2 n) (val 5 n) (st_eq n) h2' h5' (by omega) hlt (by omega)
    exact good2 hn hb hmin
  by_cases hgt : s5 n < s2 n ∨ (s5 n=s2 n ∧ val 5 n 1 < val 2 n 1)
  · obtain ⟨b,hb,hmin⟩ := win_linear (val 5 n) (val 2 n) (fun k => (st_eq n k).trans (min_comm ..))
      h5' h2' h5 hgt (by omega)
    have hb1 := hb.1.1
    refine good5 hn hp hb hmin (fun k hk => hd4 k (by omega)) ?_
    intro k hk; apply pow4mod hn hp
    have H (j : ℕ) (hj : 1 ≤ j) : tet n j ≡ n [MOD 4] := by
      obtain ⟨i,rfl⟩ : ∃ i,j=i+1 := ⟨j-1,by omega⟩; exact tet_four_odd ho i
    exact (H k (by omega)).trans (H b hb1).symm
  have hs : s2 n=s5 n := by omega
  have ha : val 2 n 1=val 5 n 1 := by omega
  have hdiv : 5∣n-1 := by
    by_contra h
    have HH := init5_le hn hp
    rw [padicValNat.eq_zero_of_not_dvd h,add_zero] at HH; omega
  obtain ⟨hv,hw⟩ := init5_one hn hdiv
  have hss : start2 n=s5 n := by omega
  obtain ⟨u,hu,hv2,hv5⟩ := tag_data hn 0
  have h02 : val 2 n 0=s5 n := by simpa [hf2] using hss
  have h05 : val 5 n 0=s5 n := by simpa only [val,delta_zero] using hv.symm
  have hst : stableDigits n 0=s5 n := by rw [st_eq,h02,h05,min_self]
  rw [hst,delta_zero] at u
  apply balanced (u:=tag n 0) (s:=s5 n) (by omega) (by omega)
  · exact fun h => ((dvd_iff_padicValNat_ne_zero hu).mp h) (by omega)
  · exact fun h => ((dvd_iff_padicValNat_ne_zero hu).mp h) (by omega)
lemma double_tet {n : ℕ} (hn : 2 ≤ n) (k : ℕ) : 2*tet n k ≤ tet n (k+1) := by
  have H (m : ℕ) (hm : 0 < m) : 2*m ≤ n^m := by
    induction m with
    | zero => omega
    | succ m ih =>
      rw [pow_succ]; by_cases he : m=0
      · subst m; simpa using hn
      · have h := ih (by omega); have := Nat.mul_le_mul (show 2*m ≤ n^m from h) hn; omega
  exact H _ (tet_pos hn k)
lemma nonunit_double {p n : ℕ} [Fact p.Prime] (hn : 2 ≤ n) (hp : p∣n) (k : ℕ) (hk : 1 ≤ k) :
    2*val p n k ≤ val p n (k+1) := by
  obtain ⟨j,rfl⟩ : ∃j,k=j+1 := ⟨k-1,by omega⟩
  rw [valstep_nonunit hn hp,valstep_nonunit hn hp,← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ (double_tet hn j)
lemma five_good {n : ℕ} (hn : 2 ≤ n) (ho : n%2=1) (hp : 5∣n) : good n := by
  obtain ⟨ha,hs,hV⟩ := odd2 hn ho
  have hpos : 0 < val 5 n 1 := by
    rw [valstep_nonunit hn hp 0]; simp only [tet,one_mul]
    exact Nat.pos_of_ne_zero ((dvd_iff_padicValNat_ne_zero (by omega)).mp hp)
  have hinc := nonunit_double hn hp
  have H (k : ℕ) (hk : 1 ≤ k) : k ≤ val 5 n k := by
    induction k with
    | zero => omega
    | succ k ih =>
      by_cases h:k=0
      · subst k; exact hpos
      · have := hinc k (by omega); have := ih (by omega); omega
  let j := s2 n+2
  have H' (l : ℕ) : val 5 n j+l*(s2 n+1) ≤ val 5 n (j+l) := by
    induction l with
    | zero => simp
    | succ l ih =>
      have hh : s2 n+1 ≤ val 5 n (j+l) := (show s2 n+1 ≤ j+l by dsimp [j]; omega).trans (H _ (by dsimp [j]; omega))
      have := hinc (j+l) (by dsimp [j]; omega)
      change val 5 n j+(l+1)*(s2 n+1) ≤ val 5 n (j+l+1)
      rw [Nat.succ_mul]; omega
  have step (k : ℕ) (_ : 1 ≤ k) : val 2 n (k+1)=val 2 n k+s2 n := by simp only [hV,Nat.add_mul,one_mul]; omega
  have ev : ∃ T, ∀ k, T ≤ k → stableDigits n k=val 2 n k := by
    refine ⟨j+val 2 n j,?_⟩; intro k hk
    obtain ⟨l,rfl⟩ : ∃ l,k=j+l := ⟨k-j,by omega⟩
    have hh := H' l; rw [Nat.mul_add,Nat.mul_one] at hh
    have hj := hV (j+l); rw [Nat.add_mul] at hj
    have hJ := hV j; rw [st_eq,min_eq_left]; omega
  obtain ⟨b,hb,hsp,hlock⟩ := lock (by omega : 0 < s2 n) _ step ev
  have hb1 := hb.1.1
  have hb2 : 2 ≤ b := by
    by_contra! hh
    have heqb : b=1 := by omega
    subst b
    have h := hlock 1 le_rfl le_rfl (by decide); rw [speed,if_pos rfl,h,hV] at hsp; omega
  apply good2 hn hb; intro k hk
  obtain ⟨l,rfl⟩ : ∃ l,k=l+1 := ⟨k-1,by omega⟩
  have h := hlock l (by omega) (by omega) hk
  rw [st_eq] at h
  have hf := hinc l (by omega)
  have hs' := step l (by omega)
  have hlt : s2 n < val 2 n l := by rw [hV]; have := Nat.mul_le_mul_right (s2 n) (by omega : 1 ≤ l); omega
  omega

lemma fifth_bound {n : ℕ} (hn : 2 ≤ n) : n^4 < 5^n := by
  by_cases h:n=2
  · subst n; decide
  obtain ⟨j,rfl⟩ : ∃j,n=j+3 := ⟨n-3,by omega⟩
  clear hn h
  induction j with
  | zero => decide
  | succ j ih =>
    have he : j+1+3=(j+3)+1 := by omega
    rw [he,pow_succ 5]; have := Nat.mul_lt_mul_of_pos_right ih (by decide : 0 < 5)
    nlinarith [Nat.zero_le (j^2),Nat.zero_le (j^3),Nat.zero_le (j^4)]
lemma bound5 {n : ℕ} (hn : 2 ≤ n) : s5 n < n := by
  have hp := Nat.le_of_dvd (show 0 < n^4-1 by have := one_lt_pow₀ (a:=n) (n:=4) (by omega) (by decide); omega)
    (pow_padicValNat_dvd (p:=5) (n:=n^4-1))
  by_contra! hh
  have hl := Nat.pow_le_pow_right (by decide : 0 < 5) hh
  have := fifth_bound hn; unfold s5 at *; omega
lemma upper5 {n : ℕ} (hn : 2 ≤ n) (hp : ¬5∣n) (k : ℕ) : val 5 n (k+1) ≤ s5 n+val 5 n k := by
  obtain ⟨hs,hbase,hc⟩ := data5 hn hp
  have hh := power_val (Or.inr ⟨rfl,hs⟩) hc (m:=delta n k) (dpos hn k).ne'
  rw [← hbase,← pow_mul] at hh
  rw [valstep_unit hn hp]; change _ ≤ s5 n+padicValNat 5 (delta n k); rw [← hh]
  have hgt := one_lt_pow₀ (a:=n) (n:=4*delta n k) (by omega) (mul_ne_zero (by decide) (dpos hn _).ne')
  exact (padicValNat_dvd_iff_le (by omega : n^(4*delta n k)-1≠0)).mp
    ((pow_padicValNat_dvd (p:=5)).trans (Nat.pow_sub_one_dvd_pow_sub_one n (dvd_mul_left _ _)))
lemma even_initial {n : ℕ} (hn : 2 ≤ n) (he : n%2=0) (hp : ¬5∣n) :
    val 5 n 2 < n ∧ (val 5 n 1=0 ∨ val 5 n 2=3*s5 n) := by
  by_cases h : 5∣n-1
  · obtain ⟨hs,hv⟩ := init5_one hn h
    obtain ⟨c,hc,hc'⟩ := split_val (p:=5) (show n-1≠0 by omega)
    have heq : n=1+5^(s5 n)*c := by rw [hs]; omega
    have hv2 : val 5 n 2=3*s5 n := by
      rw [valstep_unit hn hp 1]
      conv_lhs => arg 2; lhs; lhs; rw [heq]
      rw [power_val (Or.inr ⟨rfl,(data5 hn hp).1⟩) hc' (dpos hn 1).ne']
      change s5 n+val 5 n 1=_; omega
    have H (s : ℕ) : 3*s < 5^s := by
      induction s with
      | zero => decide
      | succ s ih => rw [pow_succ]; omega
    have hle := Nat.le_of_dvd (show 0 < n-1 by omega) (pow_padicValNat_dvd (p:=5) (n:=n-1))
    exact ⟨by have := H (s5 n); rw [← hs] at hle; omega,Or.inr hv2⟩
  · have hres : ¬5∣n^(n-1)-1 := by
      have ht : 1 ≤ n^(n-1) := Nat.one_le_pow _ _ (by omega)
      have ha : n-1 ≡ 1 [MOD 4] ∨ n-1 ≡ 3 [MOD 4] := by unfold Nat.ModEq; omega
      have hh : n%5=2 ∨ n%5=3 ∨ n%5=4 := by omega
      intro hd
      have hpow := (Nat.modEq_iff_dvd' ht).mpr hd
      rcases ha with ha | ha
      · have H := hpow.trans (pow4mod hn hp ha); rw [pow_one] at H; exact h ((Nat.modEq_iff_dvd' (by omega)).mp H)
      · have H : 1%5=(n^3)%5 := hpow.trans (pow4mod hn hp ha)
        rw [Nat.pow_mod] at H
        rcases hh with hh | hh | hh <;> rw [hh] at H <;> norm_num at H
    have hv : val 5 n 1=0 := by rw [valstep_unit hn hp 0,delta_zero,padicValNat.eq_zero_of_not_dvd hres]
    have hbound : val 5 n 2 ≤ s5 n+val 5 n 1 := upper5 hn hp 1
    have := bound5 hn; exact ⟨by omega,Or.inl hv⟩
lemma even_good {n : ℕ} (hn : 2 ≤ n) (he : n%2=0) (hp : ¬5∣n) : good n := by
  have hd : 2∣n := Nat.dvd_of_mod_eq_zero he
  have hs := (data5 hn hp).1
  obtain ⟨hi,hcases⟩ := even_initial hn he hp
  have H : n ≤ val 2 n 2 := by
    rw [valstep_nonunit hn hd 1]; simp only [tet,pow_one]
    have hh : 1 ≤ padicValNat 2 n := Nat.pos_of_ne_zero ((dvd_iff_padicValNat_ne_zero (by omega)).mp hd)
    simpa using Nat.mul_le_mul_left n hh
  have hfour (k : ℕ) (hk : 2 ≤ k) : 4∣delta n k := by
    obtain ⟨i,rfl⟩ : ∃i,k=i+2 := ⟨k-2,by omega⟩; exact four_delta_even hn he _
  have hstep (k : ℕ) (hk : 2 ≤ k) := (next5 hn hp k (hfour k hk)).1
  have HH (k : ℕ) (hk : 2 ≤ k) : n ≤ val 2 n k ∧ val 5 n k < val 2 n k := by
    induction k with
    | zero => omega
    | succ k ih =>
      by_cases h : 2 ≤ k
      · obtain ⟨h1,h2⟩ := ih h
        have := nonunit_double hn hd k (by omega); have := hstep k h; have := bound5 hn; omega
      · have heq : k=1 := by omega
        subst k; exact ⟨H,hi.trans_le H⟩
  obtain ⟨b,hb,hsp,hl⟩ := lock hs (val 5 n) hstep
    ⟨2,fun k hk => min_eq_right (HH k hk).2.le⟩
  have hb2 : 2 ≤ b := by
    by_contra! hh
    have h1 := hb.1.1; have : b=1 := by omega
    subst b
    have hsp2 := (hb.1.2 2 (by decide)).trans hsp
    rw [speed,if_pos rfl] at hsp
    rw [speed,if_neg (by decide : ¬2=1)] at hsp2
    have hst2 := hl 2 (by decide) le_rfl (by decide)
    rw [hst2] at hsp2
    change val 5 n 2 - stableDigits n 1=s5 n at hsp2
    rw [st_eq] at hsp; rw [st_eq] at hsp2
    omega
  refine good5 hn hp hb (fun k hk => (HH k (by omega)).2) (fun k hk => hfour k (by omega)) ?_
  intro k hk; apply pow4mod hn hp
  have Hz (i : ℕ) (hi : 2 ≤ i) : tet n i ≡ 0 [MOD 4] := by
    obtain ⟨j,rfl⟩ : ∃j,i=j+2 := ⟨i-2,by omega⟩; exact Nat.modEq_zero_iff_dvd.mpr (tet_four_even hn he _)
  exact (Hz k (by omega)).trans (Hz b hb2).symm

end OMA.Aux376842

open OMA.Aux376842

theorem OMA.solution : type_of% @OMA.S_oeis_a376842.main := by
  intro n hn hten
  by_cases h : n%2=1
  · by_cases h5 : 5∣n
    · exact five_good hn h h5
    · exact odd_good hn h h5
  · exact even_good hn (by omega) (by omega)
