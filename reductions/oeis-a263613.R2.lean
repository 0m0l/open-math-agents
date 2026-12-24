import OMAStatements.S_oeis_a263613

-- Credit: @PythonProgrammer77
-- For a fixed cube length the root residue selects at most one root.
-- The two remaining tests only compare middle words of reconstructed cubes.

namespace OMA.R_oeis_a263613_R2
open OMA.S_oeis_a263613 PowerSeries

lemma outer {x L h : ℕ} (pal : IsBase4Palindrome x)
    (len : (Nat.digits 4 x).length = L) (hh : h ≤ L) :
    x / 4^(L-h) = Nat.ofDigits 4 (Nat.digitsAppend 4 h (x % 4^h)).reverse := by
  rw [Nat.self_mod_pow_eq_ofDigits_take _ _ (by decide : 2 ≤ 4)]
  have eq : Nat.digitsAppend 4 h (Nat.ofDigits 4 ((Nat.digits 4 x).take h)) =
      (Nat.digits 4 x).take h :=
    (Nat.setInvOn_digitsAppend_ofDigits (by decide : 1 < 4) h).1
      ⟨List.length_take_of_le (by omega), fun _ ha =>
        Nat.digits_lt_base (by decide) (List.mem_of_mem_take ha)⟩
  unfold IsBase4Palindrome at pal
  rw [eq, List.reverse_take, pal, len, Nat.self_div_pow_eq_ofDigits_drop _ _ (by decide : 2 ≤ 4)]

lemma center {x L h : ℕ} (pal : IsBase4Palindrome x)
    (len : (Nat.digits 4 x).length = L) (hh : 2*h ≤ L) :
    let w := Nat.digitsAppend 4 (L-2*h) (x / 4^h % 4^(L-2*h))
    w.reverse = w := by
  dsimp only
  rw [Nat.self_div_pow_eq_ofDigits_drop _ _ (by decide : 2 ≤ 4),
    Nat.ofDigits_mod_pow_eq_ofDigits_take _ (by decide : 0 < 4) _
      (fun _ ha => Nat.digits_lt_base (by decide) (List.mem_of_mem_drop ha))]
  let w := ((Nat.digits 4 x).drop h).take (L-2*h)
  have eq : Nat.digitsAppend 4 (L-2*h) (Nat.ofDigits 4 w) = w :=
    (Nat.setInvOn_digitsAppend_ofDigits (by decide : 1 < 4) _).1
      ⟨List.length_take_of_le (by rw [List.length_drop]; omega), fun _ ha =>
        Nat.digits_lt_base (by decide) (List.mem_of_mem_drop (List.mem_of_mem_take ha))⟩
  unfold IsBase4Palindrome at pal
  rw [eq]
  unfold w
  rw [List.reverse_take, List.reverse_drop, pal, List.length_drop, len,
    show L-h-(L-2*h)=h by omega, List.drop_take, show L-h-h=L-2*h by omega]

lemma odd_root {r : ℕ} (hr : 0 < r) (pal : IsBase4Palindrome (r^3)) : r%2=1 := by
  by_contra h
  obtain ⟨a,ha⟩ : 2 ∣ r := by omega
  have hm : r^3%4=0 := by rw [ha, mul_pow]; omega
  let L := (Nat.digits 4 (r^3)).length
  have hl : 0 < L := (Nat.lt_digits_length_iff (by decide : 1 < 4) _).mpr (by rw [pow_zero]; exact Nat.one_le_iff_ne_zero.mpr (by positivity))
  have hb := (Nat.lt_digits_length_iff (k:=L-1) (by decide : 1 < 4) (r^3)).mp
    (show L-1 < L by omega)
  have hx := outer (h:=1) pal rfl hl
  rw [pow_one, hm, show Nat.ofDigits 4 (Nat.digitsAppend 4 1 0).reverse = 0 by decide] at hx
  exact (Nat.div_pos hb (by positivity)).ne' hx

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/189929 (via LTS Wiki)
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

/-- For stride d*4^h, the increase of the cube exceeds the entire prefix interval. -/
lemma jump {r B E d : ℕ} (lo : E*B ≤ 4*r^3) (scale : 16*E ≤ 27*d^3*B^5)
    : r^3 + E ≤ (r+d*B)^3 := by
  have bound : E ≤ 3*r^2*(d*B) := by
    apply (Nat.pow_le_pow_iff_left (by decide : 3 ≠ 0)).mp
    apply (mul_le_mul_iff_right₀ (by decide : 0 < 16)).mp
    calc
      16*E^3 = 16*E*E^2 := by ring
      _ ≤ 27*d^3*B^5*E^2 := Nat.mul_le_mul_right _ scale
      _ = 27*d^3*B^3*(E*B)^2 := by ring
      _ ≤ 27*d^3*B^3*(4*r^3)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left lo _)
      _ = 16*(3*r^2*(d*B))^3 := by ring
  calc
    _ ≤ r^3 + 3*r^2*(d*B) := Nat.add_le_add_left bound _
    _ ≤ _ := by ring_nf; omega

/-- Round the upper endpoint down to the prescribed congruence class. -/
lemma recover {r M E A : ℕ} (mp : 0 < M) (ep : 0 < E)
    (ha : r^3/E=A) (step : r^3 + E ≤ (r+M)^3) :
    r%M + M*((Nat.nthRoot 3 ((A+1)*E-1) - r%M)/M) = r := by
  let u := Nat.nthRoot 3 ((A+1)*E-1)
  have lb : r ≤ u := by
    apply (Nat.le_nthRoot_iff (by decide : 3≠0)).mpr
    have h : r^3 < (A+1)*E := (Nat.div_lt_iff_lt_mul ep).mp (by omega)
    omega
  have ub : u < r+M := by
    apply (Nat.nthRoot_lt_iff (by decide : 3≠0)).mpr
    have h := Nat.div_mul_le_self (r^3) E
    rw [ha] at h
    rw [add_mul,one_mul]
    omega
  have eq := Nat.mod_add_div r M
  have hq : (u-r%M)/M = r/M := by
    apply Nat.le_antisymm
    · apply Nat.le_of_lt_succ
      rw [Nat.div_lt_iff_lt_mul mp, Nat.mul_comm (r/M+1), mul_add, mul_one]
      omega
    · rw [Nat.le_div_iff_mul_le mp,Nat.mul_comm]; omega
  change r%M + M*((u-r%M)/M) = r
  rw [hq,eq]

lemma pin {r L h d : ℕ} (pal : IsBase4Palindrome (r^3))
    (len : (Nat.digits 4 (r^3)).length = L) (hl : 0 < L) (hh : h ≤ L)
    (dp : 0 < d) (sc : 16*4^(L-h) ≤ 27*d^3*(4^h)^5) :
    let s := r%(d*4^h)
    let A := Nat.ofDigits 4 (Nat.digitsAppend 4 h (s^3%4^h)).reverse
    r^3 / 4^(L-h) = A ∧
      s + d*4^h*((Nat.nthRoot 3 ((A+1)*4^(L-h)-1) - s)/(d*4^h)) = r := by
  have lb : 4^(L-1) ≤ r^3 :=
    (Nat.lt_digits_length_iff (by decide : 1 < 4) (r^3)).mp (by omega)
  have lo : 4^(L-h)*4^h ≤ 4*r^3 := by
    rw [← pow_add, Nat.sub_add_cancel hh, show 4^L=4*4^(L-1) by
      rw [← pow_succ', Nat.sub_add_cancel hl]]
    exact Nat.mul_le_mul_left _ lb
  have congruence : r%(d*4^h) ≡ r [MOD 4^h] :=
    Nat.mod_mod_of_dvd r (dvd_mul_left _ _)
  have e := outer pal len hh
  rw [← show (r%(d*4^h))^3 % 4^h = r^3%4^h from congruence.pow 3] at e
  exact ⟨e, recover (by positivity) (by positivity) e (jump lo sc)⟩

lemma unique {r t L h d : ℕ} (pr : IsBase4Palindrome (r^3))
    (pt : IsBase4Palindrome (t^3))
    (lr : (Nat.digits 4 (r^3)).length = L) (lt : (Nat.digits 4 (t^3)).length = L)
    (hl : 0 < L) (hh : h ≤ L) (dp : 0 < d) (sc : 16*4^(L-h) ≤ 27*d^3*(4^h)^5)
    (res : r ≡ t [MOD d*4^h]) : r = t := by
  have e := (pin pr lr hl hh dp sc).2
  unfold Nat.ModEq at res
  rw [res] at e
  exact e.symm.trans (pin pt lt hl hh dp sc).2

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/124775 (via LTS Wiki)
lemma family (k : ℕ) : IsTerm ((4^(k+1)+1)^3) ∧
    Nat.ofDigits 10 (Nat.digits 4 ((4^(k+1)+1)^3)) = (10^(k+1)+1)^3 := by
  let z := List.replicate k 0
  let L : List ℕ := [1] ++ z ++ [3] ++ z ++ [3] ++ z ++ [1]
  have value (b : ℕ) : Nat.ofDigits b L = (b^(k+1)+1)^3 := by
    simp [L,z,Nat.ofDigits_append,Nat.ofDigits_cons,Nat.ofDigits_replicate_zero,pow_succ]
    ring
  have digits : Nat.digits 4 ((4^(k+1)+1)^3) = L := by
    rw [← value 4]
    apply Nat.digits_ofDigits _ (by decide)
    · intro d hd
      simp [L,z,List.mem_replicate] at hd
      omega
    · intro h
      simp [L,List.append_assoc]
  have pal : L.reverse = L := by simp [L,z,List.reverse_append,List.append_assoc]
  exact ⟨⟨⟨_,rfl⟩,by simpa only [IsBase4Palindrome,digits] using pal⟩,digits ▸ value 10⟩

lemma family_length (k : ℕ) :
    (Nat.digits 4 ((4^(k+1)+1)^3)).length = 3*(k+1)+1 := by
  have h : (4:ℕ) ≤ 4^(k+1) := by have := Nat.pow_le_pow_right (by decide : 0 < 4) (show 1 ≤ k+1 by omega); simpa using this
  have lower := (Nat.lt_digits_length_iff (b:=4) (k:=3*(k+1)) (by decide)
    ((4^(k+1)+1)^3)).mpr (by rw [Nat.mul_comm 3, pow_mul]; gcongr; omega)
  have upper := (Nat.digits_length_le_iff (b:=4) (k:=3*(k+1)+1) (by decide)
    ((4^(k+1)+1)^3)).mpr (by
      rw [pow_succ 4 (3*(k+1)),Nat.mul_comm 3, pow_mul]
      have h1 := Nat.pow_le_pow_left (show 4*(4^(k+1)+1) ≤ 5*4^(k+1) by omega) 3
      rw [mul_pow,mul_pow] at h1
      have : 0 < (4^(k+1))^3 := by positivity
      omega)
  omega

lemma identify {r L h d : ℕ} (pr : IsBase4Palindrome (r^3))
    (lr : (Nat.digits 4 (r^3)).length = L) (hl : 4 ≤ L)
    (hh : 1 ≤ h) (hs : 3*h ≤ L) (dp : 0 < d)
    (sc : 16*4^(L-h) ≤ 27*d^3*(4^h)^5)
    (cop : Nat.Coprime d 4)
    (div : ∀ t : ℕ, IsBase4Palindrome (t^3) → (Nat.digits 4 (t^3)).length = L → d ∣ t)
    (classify : L%3=1 ∧ r%(d*4^h)%4^h=1) :
    ∃ k : ℕ, r = 4^(k+1)+1 := by
  let k := L/3-1
  have eq : L=3*(k+1)+1 := by unfold k; omega
  have pt := (family k).1.2
  have lt := (family_length k).trans eq.symm
  refine ⟨k, unique pr pt lr lt (by omega) (by omega) dp sc ?_⟩
  apply (Nat.modEq_and_modEq_iff_modEq_mul (cop.pow_right h)).mp
  refine ⟨(Nat.modEq_zero_iff_dvd.mpr (div r pr lr)).trans
    (Nat.modEq_zero_iff_dvd.mpr (div _ pt lt)).symm, ?_⟩
  have hm := classify.2
  rw [Nat.mod_mod_of_dvd r (dvd_mul_left _ _)] at hm
  have big : 1 < (4:ℕ)^h := one_lt_pow₀ (by decide) (by omega)
  have z : 4^(k+1)%4^h=0 := Nat.mod_eq_zero_of_dvd (pow_dvd_pow _ (by omega))
  rw [Nat.ModEq,hm,Nat.add_mod,z,zero_add,Nat.mod_eq_of_lt big,Nat.mod_eq_of_lt big]

/-- Odd cube length. The last h digits of the root suffice. -/
def H1 : Prop :=
  ∀ L : ℕ, 4 ≤ L → L%2 = 1 →
    let h := (L+5)/6
    let B := 4^h
    let E := 4^(L-h)
    ∀ s : ℕ, s < B → s%2 = 1 →
      let A := Nat.ofDigits 4 (Nat.digitsAppend 4 h (s^3%B)).reverse
      let y := s + B*((Nat.nthRoot 3 ((A+1)*E-1) - s)/B)
      let w := Nat.digitsAppend 4 (L-2*h) (y^3/B % 4^(L-2*h))
      y^3/E = A → w.reverse = w → L%3=1 ∧ s=1

/-- Even cube length. Divisibility by five permits the shorter suffix when L = 2 mod 6. -/
def H2 : Prop :=
  ∀ L : ℕ, 4 ≤ L → L%2 = 0 →
    let h := (L+3)/6
    let B := 4^h
    let E := 4^(L-h)
    ∀ s : ℕ, s < 5*B → 5 ∣ s → s%2 = 1 →
      let A := Nat.ofDigits 4 (Nat.digitsAppend 4 h (s^3%B)).reverse
      let y := s + 5*B*((Nat.nthRoot 3 ((A+1)*E-1) - s)/(5*B))
      let w := Nat.digitsAppend 4 (L-2*h) (y^3/B % 4^(L-2*h))
      y^3/E = A → w.reverse = w → L%3=1 ∧ s%B=1

lemma classify (oddCase : H1) (evenCase : H2) (r : ℕ)
    (pr : IsBase4Palindrome (r^3)) :
    r=0 ∨ r=1 ∨ ∃ k : ℕ, r=4^(k+1)+1 := by
  by_cases small : r < 5
  · interval_cases r
    · exact .inl rfl
    · exact .inr (.inl rfl)
    all_goals
      exfalso
      revert pr
      unfold IsBase4Palindrome
      decide
  right
  right
  let L := (Nat.digits 4 (r^3)).length
  have len : (Nat.digits 4 (r^3)).length = L := rfl
  have hl : 4 ≤ L := (Nat.lt_digits_length_iff (k:=3) (by decide : 1<4) _).mpr
    (le_trans (by decide : 4^3 ≤ (5:ℕ)^3) (Nat.pow_le_pow_left (by omega) _))
  have ho := odd_root (by omega) pr
  by_cases parity : L%2=1
  · let h := (L+5)/6
    have bh : 1 ≤ h ∧ 3*h ≤ L ∧ L ≤ 6*h := by unfold h; omega
    have scale : 16*4^(L-h) ≤ 27*1^3*(4^h)^5 := by
      rw [← pow_mul]
      have p := Nat.pow_le_pow_right (by decide : 0<4) (show L-h ≤ h*5 by omega)
      omega
    obtain ⟨a,b⟩ := pin pr len (by omega) (by omega) (by decide : 0<1) scale
    simp only [one_mul] at a b
    have ds : 2 ∣ 4^h := dvd_trans (by decide : 2 ∣ 4) (dvd_pow_self _ (by omega))
    have test := oddCase L hl parity (r%4^h) (Nat.mod_lt _ (by positivity))
      (by rw [Nat.mod_mod_of_dvd r ds,ho])
    dsimp only at test
    unfold h at b
    rw [b] at test
    have ans := test a (center pr len (by omega))
    apply identify pr len hl bh.1 bh.2.1 (by decide : 0<1) scale (by decide)
      (fun _ _ _ => one_dvd _)
    simpa only [one_mul, Nat.mod_mod] using ans
  · have pe : L%2=0 := by omega
    let h := (L+3)/6
    have bh : 1 ≤ h ∧ 3*h ≤ L ∧ L ≤ 6*h+3 := by unfold h; omega
    have scale : 16*4^(L-h) ≤ 27*5^3*(4^h)^5 := by
      have p := Nat.pow_le_pow_right (by decide : 0<4) (show L-h ≤ h*5+3 by omega)
      rw [pow_add, pow_mul] at p
      omega
    have div : ∀ t : ℕ, IsBase4Palindrome (t^3) → (Nat.digits 4 (t^3)).length = L → 5 ∣ t := by
      intro t pt lt
      exact five_dvd pt (by rw [lt]; exact Nat.even_iff.mpr pe)
    obtain ⟨a,b⟩ := pin pr len (by omega) (by omega) (by decide : 0<5) scale
    have ds : 2 ∣ 5*4^h := dvd_mul_of_dvd_right
      (dvd_trans (by decide : 2 ∣ 4) (dvd_pow_self _ (by omega))) _
    have test := evenCase L hl pe (r%(5*4^h)) (Nat.mod_lt _ (by positivity))
      (by apply Nat.dvd_of_mod_eq_zero
          rw [Nat.mod_mod_of_dvd r (dvd_mul_right 5 _)]
          exact Nat.mod_eq_zero_of_dvd (div r pr len))
      (by rw [Nat.mod_mod_of_dvd r ds,ho])
    dsimp only at test
    unfold h at b
    rw [b] at test
    exact identify pr len hl bh.1 bh.2.1 (by decide : 0<5) scale (by decide)
      div (test a (center pr len (by omega)))

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/124775 (via LTS Wiki)
lemma terms (h₁ : H1) (h₂ : H2) : a 1 = 0 ∧ a 2 = 1 ∧
    ∀ k : ℕ, a (k+3) = (10^(k+1)+1)^3 := by
  let g : ℕ → ℕ | 0 => 0 | 1 => 1 | k+2 => (4^(k+1)+1)^3
  have strict : StrictMono g := by
    apply strictMono_nat_of_lt_succ
    rintro (_|(_|k))
    · decide
    · decide
    · change (4^(k+1)+1)^3 < (4^(k+2)+1)^3
      gcongr <;> omega
  have ran : Set.range g = Set.ofPred IsTerm := by
    ext m
    change (∃ n, g n = m) ↔ IsTerm m
    constructor
    · rintro ⟨(_|(_|k)),rfl⟩
      · exact ⟨⟨0,rfl⟩,rfl⟩
      · exact ⟨⟨1,rfl⟩,rfl⟩
      · exact (family k).1
    · rintro ⟨⟨r,rfl⟩,h⟩
      rcases classify h₁ h₂ r h with rfl | rfl | ⟨k,rfl⟩
      · exact ⟨0,rfl⟩
      · exact ⟨1,rfl⟩
      · exact ⟨k+2,rfl⟩
  have inf : (Set.ofPred IsTerm).Infinite := ran ▸ Set.infinite_range_of_injective strict.injective
  have nth : Nat.nth IsTerm = g := ((Nat.nth_strictMono inf).range_inj strict).mp
    ((Nat.range_nth_of_infinite inf).trans ran.symm)
  simp only [a,term,nth]
  exact ⟨rfl,rfl,fun k => (family k).2⟩

lemma recurrence (digits : ∀ k : ℕ, a (k+3) = (10^(k+1)+1)^3) (n : ℕ) (hn : 6 < n) :
    (a n : ℤ) = 1111*(a (n-1) : ℤ)-112110*(a (n-2) : ℤ)+
      1111000*(a (n-3) : ℤ)-1000000*(a (n-4) : ℤ) := by
  obtain ⟨k,rfl⟩ : ∃ k, n=k+7 := ⟨n-7,by omega⟩
  rw [show k+7=(k+4)+3 by omega, digits,
      show k+4+3-1=(k+3)+3 by omega, digits,
      show k+4+3-2=(k+2)+3 by omega, digits,
      show k+4+3-3=(k+1)+3 by omega, digits,
      show k+4+3-4=k+3 by omega, digits]
  push_cast
  simp only [pow_add]
  ring

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a263613.main := by
  intro h₁ h₂
  obtain ⟨first,second,digits⟩ := terms h₁ h₂
  refine ⟨recurrence digits,?_⟩
  let P := PowerSeries.mk (fun n => if n = 0 then (0 : ℤ) else (a n : ℤ))
  change (X-1)*(10*X-1)*(100*X-1)*(1000*X-1)*P = _
  rw [show (X-1)*(10*X-1)*(100*X-1)*(1000*X-1)*P =
    C (1000000 : ℤ)*(X^4*P)-C 1111000*(X^3*P)+C 112110*(X^2*P)-C 1111*(X^1*P)+P by
      simp only [map_ofNat]; ring,
    show (X : PowerSeries ℤ)^2*(-7000000*X^4+6446000*X^3-336330*X^2+220*X+1) =
      -(C (7000000 : ℤ)*X^6)+C 6446000*X^5-C 336330*X^4+C 220*X^3+X^2 by
      simp only [map_ofNat]; ring]
  apply PowerSeries.ext
  intro n
  simp only [map_add,map_sub,map_neg,coeff_C_mul,coeff_X_pow_mul',coeff_X_pow, P,coeff_mk]
  by_cases small : n ≤ 6
  · interval_cases n <;> norm_num [first,second,digits 0,digits 1,digits 2,digits 3]
  · have step := recurrence digits n (by omega)
    simp (disch := omega) only [if_pos,if_neg,mul_zero,neg_zero,add_zero,sub_zero]
    linarith

end OMA.R_oeis_a263613_R2
