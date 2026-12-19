import OMAReductions.R_oeis_a263613_R1

/-! Fixed-width prefix cancellation isolates the known roots near powers of four.
In the remaining intervals the two length parities give different digit equations. -/

namespace OMA.R_oeis_a263613_R1_H1_R1

/-- With least-significant-first digits, dropping `D - h` digits retains the leading `h`.
For a palindrome their reversal evaluates to the residue modulo `b ^ h`. -/
theorem mod_pow_eq_ofDigits_reverse_drop {b x h : ℕ} (hb : 1 < b)
    (hpal : (Nat.digits b x).reverse = Nat.digits b x) :
    x % b ^ h = Nat.ofDigits b
      ((Nat.digits b x).drop ((Nat.digits b x).length - h)).reverse := by
  rw [Nat.self_mod_pow_eq_ofDigits_take h x hb, ← List.take_reverse, hpal]

/-- The leading block is the quotient written as a digit list of width `h`. -/
theorem digitsAppend_div_eq_drop {b x h : ℕ} (hb : 1 < b)
    (hh : h ≤ (Nat.digits b x).length) :
    Nat.digitsAppend b h (x / b ^ ((Nat.digits b x).length - h)) =
      (Nat.digits b x).drop ((Nat.digits b x).length - h) := by
  rw [Nat.self_div_pow_eq_ofDigits_drop _ x hb]
  apply (Nat.setInvOn_digitsAppend_ofDigits hb h).1
  refine ⟨?_, fun d hd ↦ Nat.digits_lt_base hb (List.mem_of_mem_drop hd)⟩
  rw [List.length_drop, Nat.sub_sub_self hh]

/-- The low `h` digits of a palindrome evaluate to the reversal of its width-`h` leading quotient. -/
theorem mod_pow_eq_ofDigits_reverse_digitsAppend_div {b x h : ℕ} (hb : 1 < b)
    (hpal : (Nat.digits b x).reverse = Nat.digits b x)
    (hh : h ≤ (Nat.digits b x).length) :
    x % b ^ h = Nat.ofDigits b
      (Nat.digitsAppend b h (x / b ^ ((Nat.digits b x).length - h))).reverse := by
  rw [digitsAppend_div_eq_drop hb hh, mod_pow_eq_ofDigits_reverse_drop hb hpal]

private theorem ordered_cube_cancel {x y h : ℕ} (hxy : x ≤ y) (ho : Odd x ∨ Odd y)
    (hc : x^3 ≡ y^3 [MOD 4^h]) : x ≡ y [MOD 4^h] := by
  have hf : Odd (y^2+y*x+x^2) := by
    simp only [pow_two,Nat.odd_add,Nat.odd_mul,Nat.even_mul] at *
    grind [Nat.not_even_iff_odd]
  have hp : (4^h).Coprime (y^2+y*x+x^2) := by
    exact ((hf.coprime_two_left.pow_left 2).pow_left h)
  apply (Nat.modEq_iff_dvd' hxy).mpr
  apply hp.dvd_of_dvd_mul_right
  rw [show (y-x)*(y^2+y*x+x^2) = y^3-x^3 by
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hxy
    rw [Nat.add_sub_cancel_left]
    apply Nat.eq_sub_of_add_eq
    ring]
  exact (Nat.modEq_iff_dvd' (Nat.pow_le_pow_left hxy 3)).mp hc

theorem cube_cancel {x y h : ℕ} (ho : Odd x ∨ Odd y) (hc : x^3 ≡ y^3 [MOD 4^h]) :
    x ≡ y [MOD 4^h] := by
  rcases le_total x y with le | le
  · exact ordered_cube_cancel le ho hc
  · exact (ordered_cube_cancel le ho.symm hc.symm).symm

private theorem reverse_power (j : ℕ) :
    Nat.ofDigits 4 (Nat.digitsAppend 4 (j+1) (4^j)).reverse = 1 := by
  have hd : Nat.digits 4 (4^j) = List.replicate j 0 ++ [1] := by
    simpa [Nat.digits_of_lt 4 1 (by decide) (by decide)] using
      (Nat.digits_base_pow_mul (b:=4) (k:=j) (m:=1) (by decide) (by decide))
  rw [Nat.digitsAppend,hd]
  simp [Nat.ofDigits_cons]

/-- Inside this neighborhood the unique possible offset is one. -/
theorem near_power {k j s : ℕ} (hk : 2*j+2 ≤ k) (hs : s ≤ 4^j)
    (pal : (Nat.digits 4 ((4^k+s)^3)).reverse = Nat.digits 4 ((4^k+s)^3)) : s = 1 := by
  let B := 4^k
  let S := 4^j
  let U := 4^(k-j)
  have bs : B = S*U := by dsimp [B,S,U]; rw [← pow_add]; congr 1; omega
  have us : 16*S ≤ U := by
    have h := Nat.pow_le_pow_right (by decide : 0 < 4) (show j+2 ≤ k-j by omega)
    simpa [U,S,pow_add,Nat.mul_comm] using h
  have sp : 0 < S := by dsimp [S]; positivity
  have up : 0 < U := by dsimp [U]; positivity
  have bp : 0 < B := by dsimp [B]; positivity
  have sb : s ≤ B := by rw [bs]; exact hs.trans (Nat.le_mul_of_pos_right _ up)
  have err : (B+s)^3 < B^3+B^2*U := by
    have h1 := Nat.mul_le_mul_left (B*s) sb
    have h2 := Nat.mul_le_mul_left (s*s) sb
    have h3 := Nat.mul_le_mul_left (B^2) (show 7*s < U by omega).le
    have h4 := Nat.mul_lt_mul_of_pos_left (show 7*s < U by omega) (show 0 < B^2 by positivity)
    nlinarith
  have sc : B^2*U*S=B^3 := by rw [bs]; ring
  have le : B^3 ≤ (B+s)^3 := Nat.pow_le_pow_left (by omega) _
  have len : (Nat.digits 4 ((B+s)^3)).length = 3*k+1 := by
    have p : (4:ℕ)^(3*k) = B^3 := by rw [Nat.mul_comm 3 k,pow_mul]
    have ll := (Nat.lt_digits_length_iff (b:=4) (k:=3*k) (by decide) _).mpr (p ▸ le)
    have su : B^2*U ≤ B^3 := by rw [← sc]; exact Nat.le_mul_of_pos_right _ sp
    have ul := (Nat.digits_length_le_iff (b:=4) (k:=3*k+1) (by decide) ((B+s)^3)).mpr (by rw [pow_succ 4,p]; omega)
    omega
  have d : (4:ℕ)^(3*k+1-(j+1)) = B^2*U := by
    rw [show 3*k+1-(j+1)=k*2+(k-j) by omega,pow_add,pow_mul]
  have q : (B+s)^3 / (B^2*U) = S := by
    apply Nat.div_eq_of_lt_le <;> first | positivity | nlinarith [sc]
  have pref := mod_pow_eq_ofDigits_reverse_digitsAppend_div (h:=j+1) (by decide : 1<4) pal (by change j+1 ≤ (Nat.digits 4 ((B+s)^3)).length; omega)
  have one : 1 < 4^(j+1) := by rw [pow_succ]; change 1 < S*4; omega
  change (B+s)^3 % 4^(j+1) = Nat.ofDigits 4 (Nat.digitsAppend 4 (j+1) ((B+s)^3/4^((Nat.digits 4 ((B+s)^3)).length-(j+1)))).reverse at pref
  rw [len,d,q,reverse_power] at pref
  have hmod : B+s ≡ 1 [MOD 4^(j+1)] := cube_cancel (Or.inr (by decide)) (by simpa only [Nat.ModEq,one_pow,Nat.mod_eq_of_lt one] using pref)
  have bm : B % 4^(j+1) = 0 := Nat.mod_eq_zero_of_dvd (pow_dvd_pow 4 (by omega : j+1≤k))
  have sl : s < 4^(j+1) := by rw [pow_succ]; change s < S*4; omega
  simpa [Nat.ModEq,Nat.add_mod,bm,Nat.mod_eq_of_lt sl,Nat.mod_eq_of_lt one] using hmod

private theorem ofDigits_replicate_three (h : ℕ) :
    Nat.ofDigits 4 (List.replicate h 3) + 1 = 4 ^ h := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [List.replicate_succ, Nat.ofDigits_cons, pow_succ, ← ih]
    omega

private theorem eq_replicate_three_of_ofDigits {ds : List ℕ} {h : ℕ}
    (hlen : ds.length = h) (hdigits : ∀ d ∈ ds, d < 4)
    (hmax : Nat.ofDigits 4 ds + 1 = 4 ^ h) : ds = List.replicate h 3 := by
  apply Nat.ofDigits_inj_of_len_eq (b := 4) (by decide)
  · simpa using hlen
  · exact hdigits
  · intro d hd
    have := (List.mem_replicate.mp hd).2
    omega
  · exact Nat.add_right_cancel (hmax.trans (ofDigits_replicate_three h).symm)

private theorem pal_mod_add_one_eq_pow_iff {x h : ℕ}
    (hpal : (Nat.digits 4 x).reverse = Nat.digits 4 x)
    (hh : h ≤ (Nat.digits 4 x).length) :
    x % 4 ^ h + 1 = 4 ^ h ↔ x / 4 ^ ((Nat.digits 4 x).length - h) + 1 = 4 ^ h := by
  have hb : 1 < (4 : ℕ) := by decide
  rw [mod_pow_eq_ofDigits_reverse_drop hb hpal,
    Nat.self_div_pow_eq_ofDigits_drop _ x hb]
  let ds := (Nat.digits 4 x).drop ((Nat.digits 4 x).length - h)
  change Nat.ofDigits 4 ds.reverse + 1 = 4 ^ h ↔ Nat.ofDigits 4 ds + 1 = 4 ^ h
  have hlen : ds.length = h := by
    dsimp [ds]
    rw [List.length_drop, Nat.sub_sub_self hh]
  have hdigits : ∀ d ∈ ds, d < 4 := fun _ hd ↦ Nat.digits_lt_base hb (List.mem_of_mem_drop hd)
  constructor
  · intro hmax
    have hr := eq_replicate_three_of_ofDigits (by simpa using hlen)
      (fun d hd ↦ hdigits d (List.mem_reverse.mp hd)) hmax
    have he : ds = List.replicate h 3 := by
      simpa using congrArg List.reverse hr
    rw [he, ofDigits_replicate_three]
  · intro hmax
    rw [eq_replicate_three_of_ofDigits hlen hdigits hmax, List.reverse_replicate,
      ofDigits_replicate_three]

private theorem mod_add_one_eq_iff_dvd_add_one {x a : ℕ} (ha : 0 < a) :
    x % a + 1 = a ↔ a ∣ x + 1 := by
  rw [Nat.dvd_iff_mod_eq_zero, ← Nat.mod_add_mod]
  have hle : x % a + 1 ≤ a := Nat.mod_lt _ ha
  constructor
  · intro he
    rw [he, Nat.mod_self]
  · intro he
    by_contra hne
    rw [Nat.mod_eq_of_lt (lt_of_le_of_ne hle hne)] at he
    omega

private theorem pow_four_dvd_cube_add_one_iff (r h : ℕ) :
    4 ^ h ∣ r ^ 3 + 1 ↔ 4 ^ h ∣ r + 1 := by
  cases r with
  | zero => simp
  | succ r =>
    have hfactor : (r + 1) ^ 3 + 1 = ((r + 1) + 1) * (r * (r + 1) + 1) := by ring
    have hodd : Odd (r * (r + 1) + 1) := (Nat.even_mul_succ_self r).add_odd (by decide)
    have hcop := hodd.coprime_two_left.pow_left (2 * h)
    rw [pow_mul] at hcop
    rw [hfactor]
    exact ⟨hcop.dvd_of_dvd_mul_right, fun hd ↦ dvd_mul_of_dvd_left hd _⟩

/-- Cubes of roots from `4 ^ k - 4 ^ j` through `4 ^ k - 1` are never base-4 palindromes
when `2 * j + 2 ≤ k`. -/
theorem cube_below_power_not_palindromic {j k s : ℕ}
    (hk : 2 * j + 2 ≤ k) (hs : 1 ≤ s) (hsj : s ≤ 4 ^ j) :
    (Nat.digits 4 ((4 ^ k - s) ^ 3)).reverse ≠ Nat.digits 4 ((4 ^ k - s) ^ 3) := by
  let B : ℕ := 4 ^ k
  let J : ℕ := 4 ^ j
  let A : ℕ := 4 ^ (j + 1)
  let T : ℕ := 4 ^ (3 * k - (j + 1))
  let r : ℕ := B - s
  let x : ℕ := r ^ 3
  change (Nat.digits 4 x).reverse ≠ Nat.digits 4 x
  intro hpal
  have hb : 1 < (4 : ℕ) := by decide
  have hJ : 0 < J := by dsimp [J]; positivity
  have hA : A = 4 * J := by simp [A, J, pow_succ, Nat.mul_comm]
  have hB : 0 < B := by dsimp [B]; positivity
  have hT : 0 < T := by dsimp [T]; positivity
  have hApos : 0 < A := by omega
  have hjk : j + 1 ≤ k := by omega
  have hAB : A ≤ B := Nat.pow_le_pow_right (by decide) hjk
  have hsq : A ^ 2 ≤ B := by
    change ((4 : ℕ) ^ (j + 1)) ^ 2 ≤ 4 ^ k
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hsB : s ≤ B := by change s ≤ J at hsj; omega
  have hrB : r + s = B := Nat.sub_add_cancel hsB
  have hrle : r ≤ B := by omega
  have hrlt : r < B := by omega
  have hTA : T * A = B ^ 3 := by
    dsimp [T, A, B]
    rw [← pow_add, ← pow_mul]
    congr 1
    omega
  have hdist : B ^ 3 ≤ x + 3 * B ^ 2 * s := by
    have hfactor : B ^ 3 = x + s * (B ^ 2 + B * r + r ^ 2) := by
      change B ^ 3 = r ^ 3 + s * (B ^ 2 + B * r + r ^ 2)
      rw [← hrB]
      ring
    calc
      B ^ 3 = x + s * (B ^ 2 + B * r + r ^ 2) := hfactor
      _ ≤ x + s * (B ^ 2 + B * B + B ^ 2) :=
        Nat.add_le_add_left (Nat.mul_le_mul_left s (Nat.add_le_add
          (Nat.add_le_add_left (Nat.mul_le_mul_left B hrle) _) (Nat.pow_le_pow_left hrle 2))) x
      _ = x + 3 * B ^ 2 * s := by ring
  have hsT : 3 * B ^ 2 * s ≤ T := by
    apply Nat.le_of_mul_le_mul_right _ hApos
    calc
      (3 * B ^ 2 * s) * A = (3 * s) * A * B ^ 2 := by ring
      _ ≤ A ^ 2 * B ^ 2 := by
        rw [pow_two A]
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
      _ ≤ B * B ^ 2 := Nat.mul_le_mul_right _ hsq
      _ = T * A := by rw [hTA]; ring
  have hxlt : x < B ^ 3 := Nat.pow_lt_pow_left hrlt (by decide)
  have hxlo : (A - 1) * T ≤ x := by
    have hsplit : (A - 1) * T + T = B ^ 3 := by
      rw [← Nat.add_one_mul, Nat.sub_add_cancel hApos, Nat.mul_comm, hTA]
    omega
  have hquot : x / T + 1 = A := by
    have := (Nat.le_div_iff_mul_le hT).2 hxlo
    have := (Nat.div_lt_iff_lt_mul hT).2 (show x < A * T by rwa [Nat.mul_comm, hTA])
    omega
  have hJT : J * T = 4 ^ (3 * k - 1) := by
    dsimp [J, T]
    rw [← pow_add]
    congr 1
    omega
  have hlen : (Nat.digits 4 x).length = 3 * k := by
    have hlo : 4 ^ (3 * k - 1) ≤ x := by
      rw [← hJT]
      exact (Nat.mul_le_mul_right _ (show J ≤ A - 1 by omega)).trans hxlo
    have hup : x < 4 ^ (3 * k) := by
      simpa [B, ← pow_mul, Nat.mul_comm] using hxlt
    have := (Nat.lt_digits_length_iff hb x).2 hlo
    have := (Nat.digits_length_le_iff hb x).2 hup
    omega
  have hfirst : x % A + 1 = A := by
    have hp := (pal_mod_add_one_eq_pow_iff hpal (h := j + 1) (by omega)).2
    rw [hlen] at hp
    exact hp hquot
  have hAr : A ∣ r + 1 :=
    (pow_four_dvd_cube_add_one_iff r (j + 1)).1 ((mod_add_one_eq_iff_dvd_add_one hApos).1 hfirst)
  have hABdvd : A ∣ B := Nat.pow_dvd_pow 4 hjk
  have hsdvd : A ∣ s - 1 := by
    have hdiff : B - (r + 1) = s - 1 := by omega
    exact hdiff ▸ Nat.dvd_sub hABdvd hAr
  have hsone : s = 1 := by
    by_contra hne
    have := Nat.le_of_dvd (show 0 < s - 1 by omega) hsdvd
    omega
  have hreq : r + 1 = B := by omega
  have hlast : x % B + 1 = B :=
    (mod_add_one_eq_iff_dvd_add_one hB).2 ((pow_four_dvd_cube_add_one_iff r k).2 (hreq ▸ dvd_rfl))
  have htop := (pal_mod_add_one_eq_pow_iff hpal (h := k) (by omega)).1 hlast
  rw [hlen, show 3 * k - k = k * 2 by omega, pow_mul] at htop
  change x / B ^ 2 + 1 = B at htop
  have hsmall : x < r * B ^ 2 := by
    have hrpos : 0 < r := by omega
    rw [show x = r * r ^ 2 by dsimp [x]; ring]
    exact Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left hrlt (by decide)) hrpos
  have hquotlt : x / B ^ 2 < r := (Nat.div_lt_iff_lt_mul (by positivity)).2 hsmall
  omega

open OMA.S_oeis_a263613

/-- The bounded search, covering roots with at most 21 base-four digits. -/
def H1 : Prop := ∀ r < 4^21, IsBase4Palindrome (r^3) → IsBase4Palindrome r

/-- Even-length cubes: the root is divisible by five and the two halves are reversals. -/
def H2 : Prop := ∀ k t h u : ℕ, 21 ≤ k →
    4^k + 4^((k-2)/2) < 5*t → 5*t + 4^((k-1)/2) < 4^(k+1) →
    u < 4^h → (5*t)^3 = u * 4^h + Nat.ofDigits 4 (Nat.digitsAppend 4 h u).reverse →
    IsBase4Palindrome (5*t)

/-- Odd-length cubes: the middle digit is free, and the two outer blocks are reversals. -/
def H3 : Prop := ∀ k r h u c : ℕ, 21 ≤ k →
    4^k + 4^((k-2)/2) < r → r + 4^((k-1)/2) < 4^(k+1) →
    u < 4^h → c < 4 → r^3 = (4*u+c)*4^h + Nat.ofDigits 4 (Nat.digitsAppend 4 h u).reverse →
    IsBase4Palindrome r

private theorem five_dvd {r : ℕ} (pal : IsBase4Palindrome (r^3))
    (he : Even (Nat.digits 4 (r^3)).length) : 5 ∣ r := by
  apply (by decide : Nat.Prime 5).dvd_of_dvd_pow (n:=3)
  let d := (Nat.digits 4 (r^3)).map (fun x : ℕ => (x : ℤ))
  have hp : d.Palindrome := (List.Palindrome.of_reverse_eq pal).map _
  have hd : Even d.length := by simpa [d] using he
  rw [Nat.dvd_iff_dvd_ofDigits 5 4 (-1) (by decide),Nat.ofDigits_neg_one]
  refine ⟨0,(show d.alternatingSum = 0 from ?_)⟩
  have hr := d.alternatingSum_reverse
  rw [hp.reverse_eq,pow_succ' (-1 : ℤ),hd.neg_one_pow,mul_one,neg_one_zsmul] at hr
  exact eq_zero_of_neg_eq hr.symm

private theorem root_family {k : ℕ} (hk : 0 < k) : IsBase4Palindrome (4^k+1) := by
  have h := Nat.digits_append_zeroes_append_digits (b:=4) (k:=k-1) (n:=1) (m:=1) (by decide) (by decide)
  rw [Nat.digits_of_lt 4 1 (by decide) (by decide)] at h
  simp only [List.length_singleton,show 1+(k-1)=k by omega,Nat.mul_one,Nat.add_comm 1] at h
  unfold IsBase4Palindrome
  rw [← h]
  simp

theorem main : H1 → H2 → H3 → OMA.R_oeis_a263613_R1.H1 := by
  intro small evenCase oddCase r pal
  by_cases hr : r < 4^21
  · exact small r hr pal
  let k := Nat.log 4 r
  have below : 4^k ≤ r := Nat.pow_log_le_self 4 (by intro hz; subst r; norm_num at hr)
  have above : r < 4^(k+1) := Nat.lt_pow_succ_log_self (by decide) r
  have hk : 21 ≤ k := by
    by_contra! hl
    have h := Nat.pow_le_pow_right (by decide : 0<4) (show k+1≤21 by omega)
    omega
  by_cases low : r ≤ 4^k + 4^((k-2)/2)
  · have eq : 4^k + (r-4^k) = r := by omega
    have h := near_power (k:=k) (j:=(k-2)/2) (s:=r-4^k) (by omega) (by omega) (by rw [eq]; exact pal)
    rw [show r=4^k+1 by omega]
    exact root_family (by omega)
  by_cases high : 4^(k+1) ≤ r + 4^((k-1)/2)
  · have eq : 4^(k+1) - (4^(k+1)-r) = r := by omega
    exact False.elim (cube_below_power_not_palindromic (k:=k+1) (j:=(k-1)/2) (s:=4^(k+1)-r)
      (by omega) (by omega) (by omega) (by rw [eq]; exact pal))
  let D := (Nat.digits 4 (r^3)).length
  let h := D/2
  let u := r^3 / 4^(D-h)
  have hh : h ≤ D := by dsimp [h]; omega
  have hp := mod_pow_eq_ofDigits_reverse_digitsAppend_div (b:=4) (x:=r^3) (h:=h) (by decide) pal hh
  change r^3 % 4^h = Nat.ofDigits 4 (Nat.digitsAppend 4 h u).reverse at hp
  have hu : u < 4^h := by
    apply (Nat.div_lt_iff_lt_mul (by positivity : 0<4^(D-h))).mpr
    rw [← pow_add,show h+(D-h)=D by omega]
    exact Nat.lt_base_pow_length_digits (by decide)
  have decomp := Nat.div_add_mod (r^3) (4^h)
  rw [hp] at decomp
  rcases Nat.even_or_odd D with he | ho
  · obtain ⟨t,ht⟩ := five_dvd pal he
    have hh' : D-h=h := by obtain ⟨b,hb⟩ := he; dsimp [h]; omega
    have eq : r^3 / 4^h = u := by dsimp [u]; rw [hh']
    rw [eq,Nat.mul_comm] at decomp
    rw [ht]
    apply evenCase k t h u hk (by rw [← ht]; omega) (by rw [← ht]; omega) hu
    rw [← ht]; exact decomp.symm
  · let w := r^3 / 4^h
    have hh' : D-h=h+1 := by obtain ⟨b,hb⟩ := ho; dsimp [h]; omega
    have eq : w/4 = u := by dsimp [w,u]; rw [hh',pow_succ 4,Nat.div_div_eq_div_mul]
    have hw : w = 4*u + w%4 := by rw [← eq]; exact (Nat.div_add_mod w 4).symm
    apply oddCase k r h u (w%4) hk (by omega) (by omega) hu (Nat.mod_lt _ (by decide))
    change 4^h*w + _ = _ at decomp
    rw [hw,Nat.mul_comm] at decomp
    exact decomp.symm

end OMA.R_oeis_a263613_R1_H1_R1
